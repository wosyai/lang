//! Process-private adapter for the separately approved retained Check host.
//! It receives an already selected graph by pipe and never opens a source
//! path, looks into an unselected checkout, or publishes authored effects.
use std::{collections::{BTreeMap, HashSet}, io::{self, Read, Write}};

use serde::{Deserialize, Serialize};
use wosy_compiler::{Diagnostic, MainFlowProofReceipt, ScalarCheckerScope, ScalarNamespaceBinding,
    ScalarOrderedCheckerOutcome, ScalarPreparationInputs, ScalarTargetLayout};
use wosy_project::{PackageRelativePath, SourceIdentity as ProjectSource};
use wosy_syntax::{ByteSpan, SourceIdentity, SourceSpan};

use crate::canonical_loader::{CanonicalLoadFailure, parse_canonical_ordinary_source};

type NodeId = [u8; 32];
const RESULT_CHUNK: usize = 64 * 1024;

#[derive(Clone, Copy, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
struct Binding {
    root: NodeId,
    input: NodeId,
    checker_image: NodeId,
    semantic_policy: NodeId,
    result_schema: NodeId,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    binding: Binding,
    profile: String,
    layout: Layout,
    categories: Vec<String>,
    checkpoint_key: NodeId,
    previous: Option<Vec<u8>>,
    modules: Vec<Module>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Layout {
    pointer_size: u64,
    pointer_alignment: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Module {
    source: SourceIdentity,
    text: String,
    #[serde(rename = "roles")]
    _roles: NodeId,
    edges: Vec<Edge>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Edge {
    origin: String,
    path: String,
    binding: String,
    span: ByteSpan,
    target: usize,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Frame<'a> {
    Begin { version: u16, binding: Binding },
    Chunk { offset: u64, bytes: &'a [u8] },
    End { bytes: u64, digest: NodeId },
    NoCompleteResult { version: u16 },
}

#[derive(Serialize)]
#[serde(tag = "state", rename_all = "snake_case")]
enum Response {
    Complete { report: Vec<Entry>, consumed_previous: bool, checkpoint: Option<Vec<u8>> },
}

#[derive(Serialize)]
enum Entry {
    Diagnostic(Diagnostic),
    Evidence { origin: SourceSpan, owned: serde_json::Value },
    Effects { origin: SourceSpan, deferred: Effects },
}

#[derive(Serialize)]
struct Effects {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    code: serde_json::Value,
    files: Vec<FileEffect>,
    stdout_span: Option<SourceSpan>,
    stderr_span: Option<SourceSpan>,
    code_span: Option<SourceSpan>,
    files_span: Option<SourceSpan>,
}

#[derive(Serialize)]
struct FileEffect {
    path: String,
    bytes: Vec<u8>,
    path_span: Option<SourceSpan>,
    bytes_span: Option<SourceSpan>,
}

fn frame(writer: &mut impl Write, value: Frame<'_>) -> io::Result<()> {
    let bytes = serde_json::to_vec(&value)?;
    let length = u32::try_from(bytes.len()).map_err(|_| io::ErrorKind::InvalidData)?;
    writer.write_all(&length.to_be_bytes())?;
    writer.write_all(&bytes)
}

struct ResultWriter<'a, W> {
    out: &'a mut W,
    offset: u64,
    hash: blake3::Hasher,
    bytes: Vec<u8>,
}

impl<W: Write> ResultWriter<'_, W> {
    fn seal_chunk(&mut self) -> io::Result<()> {
        frame(self.out, Frame::Chunk { offset: self.offset, bytes: &self.bytes })?;
        self.hash.update(&self.bytes);
        self.offset = self.offset.checked_add(self.bytes.len() as u64).ok_or(io::ErrorKind::InvalidData)?;
        self.bytes.clear();
        Ok(())
    }
}

impl<W: Write> Write for ResultWriter<'_, W> {
    fn write(&mut self, mut incoming: &[u8]) -> io::Result<usize> {
        let size = incoming.len();
        while !incoming.is_empty() {
            let take = incoming.len().min(RESULT_CHUNK - self.bytes.len());
            self.bytes.extend_from_slice(&incoming[..take]);
            incoming = &incoming[take..];
            if self.bytes.len() == RESULT_CHUNK { self.seal_chunk()?; }
        }
        Ok(size)
    }

    fn flush(&mut self) -> io::Result<()> { self.out.flush() }
}

fn emit(out: &mut impl Write, binding: Binding, response: Option<Response>) -> io::Result<()> {
    let Some(response) = response else { return frame(out, Frame::NoCompleteResult { version: 2 }); };
    frame(out, Frame::Begin { version: 2, binding })?;
    let mut writer = ResultWriter { out, offset: 0, hash: blake3::Hasher::new(), bytes: Vec::with_capacity(RESULT_CHUNK) };
    serde_json::to_writer(&mut writer, &response)?;
    if !writer.bytes.is_empty() { writer.seal_chunk()?; }
    frame(writer.out, Frame::End { bytes: writer.offset, digest: *writer.hash.finalize().as_bytes() })
}

fn graph_order(modules: &[Module]) -> Option<Vec<usize>> {
    let mut entered = vec![false; modules.len()];
    let mut active = vec![false; modules.len()];
    let mut order = Vec::with_capacity(modules.len());
    let mut work = vec![(0usize, 0usize)];
    *entered.first_mut()? = true;
    active[0] = true;
    order.push(0);
    while let Some((module, edge)) = work.last_mut() {
        let Some(next) = modules.get(*module)?.edges.get(*edge) else {
            active[*module] = false;
            work.pop();
            continue;
        };
        *edge += 1;
        if *active.get(next.target)? { return None; }
        if !std::mem::replace(&mut entered[next.target], true) {
            active[next.target] = true;
            order.push(next.target);
            work.push((next.target, 0));
        }
    }
    order.iter().copied().eq(0..modules.len()).then_some(order)
}

fn terminal_report(report: MainFlowProofReceipt, texts: &BTreeMap<ProjectSource, String>) -> Option<Vec<Entry>> {
    let mut entries: Vec<Entry> = super::ordered_check_diagnostics(&report, texts).ok()?
        .into_iter().map(Entry::Diagnostic).collect();
    for failure in report.directives {
        let source = failure.source.clone();
        let span = |range| Some(SourceSpan::new(source.clone(), range));
        let origin = SourceSpan::new(source.clone(), failure.directive);
        let axes = failure.witness.axes().map(|(binding, ty)| serde_json::json!([binding, ty])).collect::<Vec<_>>();
        let mut rows = Vec::new();
        for row in 0..failure.witness.row_count() {
            let mut columns = Vec::new();
            for ax in 0..axes.len() {
                columns.push(serde_json::to_value(failure.witness.intervals_at(row, ax)?.collect::<Vec<_>>()).ok()?);
            }
            rows.push(serde_json::json!({ "intervals": columns, "equal_axes": failure.witness.row_equal_axes(row)? }));
        }
        entries.push(Entry::Evidence { origin: origin.clone(), owned: serde_json::json!({
            "operation": format!("{:?}",failure.operation), "condition": failure.condition,
            "axes": axes, "rows": rows, "equal_axes": failure.witness.equal_axes(),
        }) });
        entries.push(Entry::Effects { origin, deferred: Effects {
            stdout: failure.stdout().to_vec(), stderr: failure.stderr().to_vec(),
            code: serde_json::to_value(failure.code()).ok()?,
            files: failure.files().iter().map(|file| FileEffect {
                path: file.path.to_string(), bytes: file.text.to_vec(),
                path_span: span(file.path_span), bytes_span: span(file.text_span),
            }).collect(),
            stdout_span: span(failure.stdout_span()), stderr_span: span(failure.stderr_span()),
            code_span: span(failure.code_span()), files_span: span(failure.files_span()),
        }});
    }
    Some(entries)
}

fn evaluation(request: Request) -> Option<Response> {
    let target_layout = ScalarTargetLayout { pointer_size: request.layout.pointer_size, pointer_alignment: request.layout.pointer_alignment };
    if !matches!(target_layout, ScalarTargetLayout::NATIVE64 | ScalarTargetLayout::WASM32)
        || request.profile.is_empty()
    { return None; }
    let order = graph_order(&request.modules)?;
    let sources: Vec<_> = request.modules.iter().map(|module| module.source.clone()).collect();
    let ids: HashSet<_> = sources.iter().map(|source| (&source.project, &source.package, &source.path)).collect();
    if ids.len() != sources.len() { return None; }
    let mut ordinary = Vec::new();
    let mut proofs = Vec::new();
    let mut texts = BTreeMap::new();
    for (index, module) in request.modules.into_iter().enumerate() {
        if blake3::hash(module.text.as_bytes()).to_hex().as_str() != module.source.revision { return None; }
        let path = PackageRelativePath::new(module.source.path.clone().into()).ok()?;
        let project = ProjectSource::new(module.source.project.clone(), module.source.package.clone(), path);
        let selected_package = module.source.project == sources[0].project && module.source.package == sources[0].package;
        let parsed = if selected_package {
            let parse = if index == 0 { wosy_compiler::parse_configured_root_proof_source }
                else { wosy_compiler::parse_configured_proof_source };
            parse(module.source.clone(), module.text, &request.categories)
                .map(|(text, proof)| (text, Parsed::Proof(proof)))
                .map_err(|output| CanonicalLoadFailure::Syntax {
                    source: output.result.source, text: output.result.text, diagnostics: output.diagnostics,
                })
        } else {
            parse_canonical_ordinary_source(module.source.clone(), module.text, &request.categories, false, true, None)
                .map(|(text, declarations)| (text, Parsed::Ordinary(declarations)))
        };
        let (text, parsed) = match parsed {
            Ok(pair) => pair,
            Err(CanonicalLoadFailure::Syntax { diagnostics, .. } | CanonicalLoadFailure::Derivation { diagnostics, .. }) =>
                return Some(Response::Complete { report: diagnostics.into_iter().map(Entry::Diagnostic).collect(),
                    consumed_previous: false, checkpoint: None }),
            Err(_) => return None,
        };
        let namespaces = parsed.declarations().namespaces().collect::<Vec<_>>();
        if namespaces.len() != module.edges.len() { return None; }
        let mut bindings = Vec::with_capacity(namespaces.len());
        for (declaration, edge) in namespaces.into_iter().zip(module.edges) {
            let path: String = serde_json::from_str(&declaration.path).ok()?;
            let target = sources.get(edge.target)?;
            // The host has already resolved the selected target id against
            // the canonical package graph. Its path can be anchored below a
            // declared source root; the authored edge remains relative.
            let declared = PackageRelativePath::new(path.into()).ok()?;
            let imported = PackageRelativePath::new(edge.path.into()).ok()?;
            let resolved = PackageRelativePath::new(target.path.clone().into()).ok()?;
            if declaration.package != edge.origin || declaration.binding != edge.binding || declaration.span != edge.span
                || declared != imported || !resolved.as_path().ends_with(imported.as_path())
            { return None; }
            bindings.push(ScalarNamespaceBinding { binding: edge.binding, target: target.clone(), span: edge.span });
        }
        texts.insert(project, text);
        match parsed {
            Parsed::Ordinary(declarations) => ordinary.push((declarations, bindings)),
            Parsed::Proof(declarations) => proofs.push((declarations, bindings)),
        }
    }
    let prepared = wosy_compiler::prepare_loaded_scalar_ordered_local_proof_contexts(
        ordinary, proofs, order.into_iter().map(|i| sources[i].clone()).collect(),
        ScalarPreparationInputs { target_layout }, ScalarCheckerScope::MainFlowOnly, Vec::new());
    let evaluated = prepared.and_then(|prepared| prepared.run_main_flow_with_startup_checkpoint(
        request.checkpoint_key, request.previous.as_deref()));
    match evaluated {
        Ok((report, checkpoint, consumed_previous)) =>
            Some(Response::Complete { report: terminal_report(report, &texts)?, consumed_previous, checkpoint }),
        Err(ScalarOrderedCheckerOutcome::Invalid(diagnostics)) =>
            Some(Response::Complete { report: diagnostics.into_iter().map(Entry::Diagnostic).collect(),
                consumed_previous: false, checkpoint: None }),
        Err(_) => None,
    }
}

enum Parsed {
    Ordinary(wosy_compiler::ScalarSourceDeclarations),
    Proof(wosy_compiler::ScalarProofDeclarations),
}

impl Parsed {
    fn declarations(&self) -> &wosy_compiler::ScalarSourceDeclarations {
        match self { Self::Ordinary(value) => value, Self::Proof(value) => value.declarations() }
    }
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum InputFrame {
    Begin { version: u16, binding: Binding },
    Chunk { offset: u64, bytes: Vec<u8> },
    End { bytes: u64, digest: NodeId },
}

fn read_frame(input: &mut impl Read) -> io::Result<InputFrame> {
    let mut count = [0; 4];
    input.read_exact(&mut count)?;
    let count = u32::from_be_bytes(count) as usize;
    if count == 0 || count > 1 << 20 { return Err(io::ErrorKind::InvalidData.into()); }
    let mut bytes = vec![0; count];
    input.read_exact(&mut bytes)?;
    serde_json::from_slice(&bytes).map_err(io::Error::other)
}

struct RequestReader<R> {
    input: R,
    count: u64,
    digest: blake3::Hasher,
    chunk: io::Cursor<Vec<u8>>,
    sealed: bool,
}

impl<R: Read> Read for RequestReader<R> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if out.is_empty() { return Ok(0); }
        loop {
            let read = self.chunk.read(out)?;
            if read > 0 || self.sealed { return Ok(read); }
            match read_frame(&mut self.input)? {
                InputFrame::Chunk { offset, bytes } if offset == self.count && !bytes.is_empty() && bytes.len() <= RESULT_CHUNK => {
                    self.count = self.count.checked_add(bytes.len() as u64).ok_or(io::ErrorKind::InvalidData)?;
                    self.digest.update(&bytes);
                    self.chunk = io::Cursor::new(bytes);
                }
                InputFrame::End { bytes, digest } if bytes == self.count && digest == *self.digest.finalize().as_bytes() => {
                    let mut trailing = [0; 1];
                    if self.input.read(&mut trailing)? != 0 { return Err(io::ErrorKind::InvalidData.into()); }
                    self.sealed = true;
                }
                _ => return Err(io::ErrorKind::InvalidData.into()),
            }
        }
    }
}

pub(crate) fn serve(input: impl Read, mut output: impl Write) -> io::Result<()> {
    let mut input = io::BufReader::new(input);
    let InputFrame::Begin { version: 2, binding } = read_frame(&mut input)? else {
        return Err(io::ErrorKind::InvalidData.into());
    };
    let mut reader = RequestReader { input, count: 0, digest: blake3::Hasher::new(), chunk: io::Cursor::default(), sealed: false };
    let request: Request = serde_json::from_reader(&mut reader)?;
    if !reader.sealed || request.binding != binding { return Err(io::ErrorKind::InvalidData.into()); }
    emit(&mut output, binding, evaluation(request))?;
    output.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn packet(text: &str, key: NodeId, previous: Option<Vec<u8>>, layout: ScalarTargetLayout) -> serde_json::Value {
        serde_json::json!({
            "binding": { "root": ([0u8;32].to_vec()), "input": key,
                "checker_image": ([1u8;32].to_vec()), "semantic_policy": ([2u8;32].to_vec()), "result_schema": ([3u8;32].to_vec()) },
            "profile": "dev", "layout": layout, "categories": [], "checkpoint_key": key, "previous": previous,
            "modules": [{ "source": SourceIdentity::new("project".into(), "app".into(), "src/main.w".into(),
                blake3::hash(text.as_bytes()).to_hex().to_string()),
                "text": text, "roles": ([0u8;32].to_vec()), "edges": [] }]
        })
    }

    fn input(packet: &serde_json::Value) -> Vec<u8> {
        let mut input = Vec::new();
        let binding = serde_json::from_value(packet["binding"].clone()).unwrap();
        let bytes = serde_json::to_vec(packet).unwrap();
        frame(&mut input, Frame::Begin { version: 2, binding }).unwrap();
        let mut offset = 0;
        for chunk in bytes.chunks(RESULT_CHUNK) {
            frame(&mut input, Frame::Chunk { offset, bytes: chunk }).unwrap();
            offset += chunk.len() as u64;
        }
        frame(&mut input, Frame::End { bytes: offset, digest: *blake3::hash(&bytes).as_bytes() }).unwrap();
        input
    }

    fn complete(input: &[u8]) -> serde_json::Value {
        let mut output = Vec::new();
        serve(input, &mut output).unwrap();
        let mut view = output.as_slice();
        let InputFrame::Begin { version: 2, .. } = read_frame(&mut view).unwrap() else { panic!("missing report") };
        let mut reader = RequestReader { input: view, count: 0, digest: blake3::Hasher::new(), chunk: io::Cursor::default(), sealed: false };
        let result = serde_json::from_reader(&mut reader).unwrap();
        assert!(reader.sealed);
        result
    }

    #[test]
    fn provider_sealed_round_trip_reuses_incumbent_startup_and_invalidates_a_source_edit() {
        let original = r#"%%start
            core.require(true, { .stdout = "failure"; .stderr = ""; .code = 9; .files = []; });
        %%end"#;
        let changed = original.replace("require(true", "require(false");
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let cold = complete(&input(&packet(original, [1; 32], None, layout)));
            assert_eq!(cold["state"], "complete");
            assert_eq!(cold["consumed_previous"], false);
            let checkpoint: Vec<u8> = serde_json::from_value(cold["checkpoint"].clone()).unwrap();
            let warm = complete(&input(&packet(original, [1; 32], Some(checkpoint.clone()), layout)));
            assert_eq!(warm["report"], cold["report"]);
            assert_eq!(warm["consumed_previous"], true);
            let edited = complete(&input(&packet(&changed, [2; 32], Some(checkpoint), layout)));
            assert_eq!(edited["consumed_previous"], false);
            assert_eq!(edited["report"][1]["Effects"]["deferred"]["stdout"], serde_json::json!(b"failure"));
        }
    }

    #[test]
    fn provider_consumes_the_original_qualified_startup_require() {
        let original = "%%start\nlib = namespace app \"library.w\";\nlib.check_value(7);\n%%end\n";
        let leaf = |gate| format!("%%start\nunit(i8) check_value = fn(entry) {{\ncore.require(entry == {gate}, {{ .stdout = \"changed\"; .stderr = \"\"; .code = 19; .files = []; }});\n}};\n%%end\n");
        let prefix = original.find("lib = namespace").unwrap() as u32;
        let end = original.find(";").unwrap() as u32;
        let root_source = SourceIdentity::new("project".into(), "app".into(), "src/main.w".into(),
            blake3::hash(original.as_bytes()).to_hex().to_string());
        let (_, root) = wosy_compiler::parse_configured_root_proof_source(root_source, original.into(), &[]).ok().unwrap();
        let span = root.declarations().namespaces().next().unwrap().span;
        assert_eq!(span.start, prefix);
        assert!(span.end == end || span.end == end+1);
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let typed = |gate, key, previous| {
                let child = leaf(gate);
                let mut request = packet(original, key, previous, layout);
                let modules = request["modules"].as_array_mut().unwrap();
                modules[0]["edges"] = serde_json::json!([{ "origin": "app", "path": "library.w",
                    "binding": "lib", "span": span, "target": 1 }]);
                modules.push(serde_json::json!({
                    "source": SourceIdentity::new("project".into(), "app".into(), "src/library.w".into(),
                        blake3::hash(child.as_bytes()).to_hex().to_string()),
                    "text": child, "roles": ([0u8;32].to_vec()), "edges": []
                }));
                request
            };
            let cold = complete(&input(&typed(7, [1;32], None)));
            let bytes: Vec<u8> = serde_json::from_value(cold["checkpoint"].clone()).unwrap();
            let warm = complete(&input(&typed(7, [1;32], Some(bytes.clone()))));
            assert_eq!(warm["report"], cold["report"]);
            assert_eq!(warm["consumed_previous"], true);
            let after = complete(&input(&typed(8, [2;32], Some(bytes))));
            assert_eq!(after["consumed_previous"], false);
            assert_eq!(after["report"][1]["Effects"]["deferred"]["stdout"], serde_json::json!(b"changed"));
        }
    }

    #[test]
    fn provider_rejects_unsealed_or_trailing_input_before_writing_any_result() {
        let mut bytes = input(&packet("%%start %%end", [1; 32], None, ScalarTargetLayout::NATIVE64));
        let mut output = Vec::new();
        assert!(serve(&bytes[..bytes.len()-1], &mut output).is_err());
        assert!(output.is_empty());
        bytes.push(0);
        assert!(serve(bytes.as_slice(), &mut output).is_err());
        assert!(output.is_empty());
    }
}
