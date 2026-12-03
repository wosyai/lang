//! Source-owned lowering of unconditional, literal Check obligations.
use super::*;
use crate::scalar::{derive_scalar_declarations_from_cst, ScalarBlockItem, ScalarExpression as Expr, ScalarItem};
use wosy_syntax::{ByteSpan, SyntaxKind};

pub struct StraightLineCheck { image: [u8; 32] }
impl StraightLineCheck {
    pub fn new(image: [u8; 32]) -> Self { Self { image } }
}

// Only main-flow calls with no authored imports, namespace, shadowing
// declaration, or alternative overload are admitted by this lowering.
enum TypedObligation {
    Require { predicate: bool, origin: SourceSpan, output: DeferredCheckEffects },
}

type Fault = Box<dyn std::error::Error + Send + Sync>;
impl NativeMainFlowChecker for StraightLineCheck {
    type Evidence = ();
    fn version(&self) -> NativeMainFlowVersion {
        NativeMainFlowVersion { image: self.image, semantics: *b"WOSY literal obligation rules v1", evidence_schema: *b"WOSY deferred check effect ABI 1" }
    }
    fn check(&self, source: &NativeMainFlowSource, _: Option<&NativeCheckReport<()>>) -> Result<NativeCheckProgress<()>, Fault> {
        let cst = source.canonical();
        let root = cst.root.children().find(|n| n.kind()==SyntaxKind::Root).ok_or("missing source root")?;
        let mut count = 0;
        for node in root.children() {
            match node.kind() {
                SyntaxKind::Item if node.children().all(|item| item.kind()==SyntaxKind::TopLevelItem) => count += 1,
                SyntaxKind::BoundaryStart | SyntaxKind::BoundaryEnd | SyntaxKind::TypedComment => (),
                _ => return Err(format!("Check lowering not implemented for {:?}",node.kind()).into()),
            }
        }
        let declarations = derive_scalar_declarations_from_cst(cst);
        if declarations.items().len()!=count { return Err("Check lowering did not cover every authored item".into()) }
        let loc = |range: ByteSpan| SourceSpan::new(cst.source.clone(),range);
        let mut program = Vec::new();
        for item in declarations.items() {
            let ScalarItem::Executable(ScalarBlockItem::Expression(Expr::Call { receiver, name, arguments, type_arguments, span, .. })) = item else { return Err("expected a Check obligation".into()) };
            if receiver.as_deref()!=Some("core") || name!="require" || !type_arguments.is_empty() { return Err("Check call lowering not implemented".into()) }
            let [Expr::Boolean {value,..}, Expr::StructLiteral {fields,..}] = arguments.as_slice() else { return Err("require expects a predicate and effect record; nonliteral lowering not implemented".into()) };
            let (mut stdout,mut stderr,mut code,mut files)=(None,None,None,None);
            for field in fields {
                match (field.name.as_ref(), &field.value) {
                    ("stdout",Expr::Utf8{value,span}) if stdout.is_none() => stdout=Some((value.clone(),loc(*span))),
                    ("stderr",Expr::Utf8{value,span}) if stderr.is_none() => stderr=Some((value.clone(),loc(*span))),
                    ("code",Expr::Integer{value,span}) if code.is_none() => code=Some((u8::try_from(value).map_err(|_|"Check status outside byte range")?,loc(*span))),
                    ("files",Expr::ArrayLiteral{elements,span}) if files.is_none() => files=Some((text_files(elements,&loc)?,loc(*span))),
                    _ => return Err(format!("unhandled, duplicate or mistyped Check effect {}",field.name).into()),
                }
            }
            let ((stdout,out),(stderr,err),(code,status),(files,file))=(stdout.ok_or("missing stdout")?,stderr.ok_or("missing stderr")?,code.ok_or("missing code")?,files.ok_or("missing files")?);
            program.push(TypedObligation::Require { predicate:*value, origin:loc(*span), output:DeferredCheckEffects {stdout,stderr,code:code.into(),files,stdout_span:Some(out),stderr_span:Some(err),code_span:Some(status),files_span:Some(file)} });
        }
        let entries=program.into_iter().filter_map(|obligation| match obligation {
            TypedObligation::Require { predicate:true,.. }=>None,
            TypedObligation::Require { predicate:false,origin,output }=>Some(NativeCheckEntry::Effects {origin,deferred:output}),
        }).collect();
        Ok(NativeCheckProgress::Complete(NativeCheckReport::from_ordered(entries)))
    }
}

fn text_files(elements:&[Expr],loc:&impl Fn(wosy_syntax::ByteSpan)->SourceSpan)->Result<Vec<DeferredCheckFile>,Fault>{
    elements.iter().map(|element| {
        let Expr::StructLiteral {fields,..}=element else {return Err("Check file requires an output record".into())};
        let (mut path,mut text)=(None,None);
        for field in fields {
            match (field.name.as_ref(),&field.value) {
                ("path",Expr::Utf8{value,span}) if path.is_none()=>path=Some((String::from_utf8(value.clone())?,loc(*span))),
                ("text",Expr::Utf8{value,span}) if text.is_none()=>text=Some((value.clone(),loc(*span))),
                ("state",_)=>return Err("structured Check state lowering not implemented".into()),
                _=>return Err("duplicate, mistyped, or unknown Check file field".into()),
            }
        }
        let (path,path_span)=path.ok_or("missing file path")?;
        let (bytes,bytes_span)=text.ok_or("missing file text")?;
        Ok(DeferredCheckFile {path,bytes,path_span:Some(path_span),bytes_span:Some(bytes_span)})
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn actual_authored_obligations() {
        for target in [ScalarTargetLayout::NATIVE64,ScalarTargetLayout::WASM32] {
            for (predicate,expected) in [("true",0),("false",1)] {
                let text = format!("%%start\ncore.require({predicate}, {{ .stdout = \"observed\"; .stderr = \"\"; .code = 19; .files = []; }});\n%%end\n");
                let owner=SourceIdentity::new("p".into(),"p".into(),"main.w".into(),"fixture".into());
                let fresh=wosy_syntax::parse_with_snapshot(owner.clone(),text.clone(),&[]);
                let shape=wosy_syntax::main_flow_semantic_shape(&fresh).unwrap();
                let source=NativeMainFlowSource { parsed:fresh, layout:target, profile:"test".into(), categories:Box::default(), shape };
                let NativeCheckProgress::Complete(report)=StraightLineCheck::new([0;32]).check(&source,None).unwrap() else {panic!("missing verdict")};
                assert!(source.admits(&report));
                assert_eq!(report.ordered().len(),expected);
                if expected!=0 { let NativeCheckEntry::Effects { deferred,.. }=&report.ordered()[0] else {panic!("no effects")}; assert_eq!(deferred.stdout,b"observed"); assert_eq!(deferred.code,19.into()); }
            }
        }
    }
}
