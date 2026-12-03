//! Source-owned lowering of unconditional, literal Check obligations.
use super::*;
use std::collections::BTreeMap;
use crate::scalar::ScalarType;
use crate::scalar::{derive_scalar_declarations_from_cst, ScalarBlockItem, ScalarExpression as Expr, ScalarItem};
use wosy_syntax::{ByteSpan, SyntaxKind};

pub struct StraightLineCheck { image: [u8; 32], package: bool, dependencies:bool }
impl StraightLineCheck {
    pub fn new(image: [u8; 32]) -> Self { Self { image, package:false, dependencies:false } }
    pub fn including_dependencies(mut self)->Self {self.package=true;self.dependencies=true;self}
    pub fn including_package(mut self, package:bool)->Self { self.package=package; self }
}

// Only main-flow calls with no authored imports, namespace, shadowing
// declaration, or alternative overload are admitted by this lowering.
use crate::scalar::CoreOperationId as ObligationKind;
pub(crate) fn check_builtin(receiver: Option<&str>, name: &str) -> Option<ObligationKind> {
    if receiver != Some("core") { return None; }
    ObligationKind::from_name(name).filter(|id| matches!(id, ObligationKind::Require | ObligationKind::Narrow))
}

struct TypedObligation { kind: ObligationKind, predicate: bool, origin: SourceSpan, output: DeferredCheckEffects }

type Fault = Box<dyn std::error::Error + Send + Sync>;
impl NativeMainFlowChecker for StraightLineCheck {
    type Evidence = Vec<(SourceSpan,u64)>;
    fn accepts_graph(&self)->bool {true}
    fn accepts_locked_git_graph(&self)->bool {true}
    fn accepts_dependency_roots(&self)->bool {self.dependencies}
    fn accepts_primary_roots(&self)->bool {self.package}
    fn version(&self) -> NativeMainFlowVersion {
        NativeMainFlowVersion { image: self.image, semantics: if self.dependencies { *b"WOSY dependency Check roots v001" } else if self.package { *b"WOSY package obligation rules v1" } else { *b"WOSY literal obligation rules v1" }, evidence_schema: *b"WOSY Check scalar witness ABI v2" }
    }
    fn check(&self, source: &NativeMainFlowSource, _: Option<&NativeCheckReport<Self::Evidence>>) -> Result<NativeCheckProgress<Self::Evidence>, Fault> {
        if source.dependency_roots.is_some()!=self.dependencies || source.primary_roots.is_some()!=self.package {
            return Err("Check evaluator scope does not match authenticated source".into());
        }
        let graph=std::iter::once((&source.parsed,&source.entry_bindings))
            .chain(source.graph.iter().map(|(source,bindings)|(source,bindings))).collect::<Vec<_>>();
        let mut scopes=vec![vec![0]];
        let mut packages=BTreeMap::<_,Vec<_>>::new();
        for &index in source.dependency_roots.iter().flatten() {
            packages.entry(&graph[index].0.result().source.package).or_default().push(index);
        }
        scopes.extend(packages.into_values());
        let index=graph.iter().enumerate().map(|(index,(parse,_))|(&parse.result().source,index))
            .collect::<std::collections::HashMap<_,_>>();
        let mut output=Vec::new();
        for (scope,roots) in scopes.into_iter().enumerate() {
            let mut members=std::collections::BTreeSet::new();
            let mut pending=roots.clone();
            if scope==0 {pending.extend(source.primary_roots.iter().flatten());}
            while let Some(proposed)=pending.pop(){
                if !members.insert(proposed){continue;}
                for edge in graph[proposed].1 {
                    pending.push(*index.get(&edge.target).ok_or("authenticated namespace target missing")?);
                }
            }
            let members=members.into_iter().collect::<Vec<_>>();
            let initialized=source.initialization_order.iter().filter(|key|index.get(key)
                .is_some_and(|index|members.binary_search(index).is_ok())).cloned().collect();
            let prepared=members.iter().map(|member|graph[*member]).collect::<Vec<_>>();
            let initializers=if scope==0 {vec![0]} else {
                source.dependency_entries.iter().copied().filter(|entry|roots.contains(entry)).collect()
            };
            let initializers=initializers.iter().map(|root|members.binary_search(root).expect("admitted root selected")).collect::<Vec<_>>();
            let package=members.binary_search(&roots[0]).expect("admitted root owner selected");
            match self.check_package(&prepared,package,&initializers,initialized,source.layout())? {
                NativeCheckProgress::Complete(report)=>output.extend(report.0),
                other=>return Ok(other),
            }
        }
        let mut seen=std::collections::HashSet::new();
        output.retain(|entry| match entry {
            NativeCheckEntry::Effects {origin,..}=>seen.insert((origin.clone(),false)),
            NativeCheckEntry::Evidence {origin,..}=>seen.insert((origin.clone(),true)),
            NativeCheckEntry::Diagnostic(_)=>true,
        });
        Ok(NativeCheckProgress::Complete(NativeCheckReport::from_ordered(output)))
    }
}

impl StraightLineCheck {
    fn check_package(
        &self, authored:&[(&wosy_syntax::FreshParseResult,&Vec<crate::ScalarNamespaceBinding>)],
        package:usize, initializers:&[usize], initialization_order:Vec<SourceIdentity>, layout:ScalarTargetLayout,
    )->Result<NativeCheckProgress<Vec<(SourceSpan,u64)>>,Fault>{
        let cst = authored[package].0.result().canonical_cst();
        let root = cst.root.children().find(|n| n.kind()==SyntaxKind::Root).ok_or("missing source root")?;
        let mut count = 0;
        for node in root.children() {
            match node.kind() {
                SyntaxKind::Item if node.children().all(|item| matches!(item.kind(),SyntaxKind::TopLevelItem|SyntaxKind::BindingDecl|SyntaxKind::FunctionDecl|SyntaxKind::ExternDecl|SyntaxKind::NamespaceDecl)) => count += 1,
                SyntaxKind::BindingDecl | SyntaxKind::FunctionDecl | SyntaxKind::ExternDecl | SyntaxKind::NamespaceDecl => count += 1,
                SyntaxKind::BoundaryStart | SyntaxKind::BoundaryEnd | SyntaxKind::TypedComment => (),
                _ => return Err(format!("Check lowering not implemented for {:?}",node.kind()).into()),
            }
        }
        let declarations = derive_scalar_declarations_from_cst(cst);
        if declarations.items().len()!=count { return Err("Check lowering did not cover every authored item".into()) }
        let mut graph=Vec::with_capacity(authored.len());
        for (authored,edges) in authored {
            let root=authored.result().canonical_root.root.children().find(|node|node.kind()==SyntaxKind::Root).ok_or("missing imported source root")?;
            if root.children().any(|node| !match node.kind() {
                SyntaxKind::BoundaryStart|SyntaxKind::BoundaryEnd|SyntaxKind::TypedComment|SyntaxKind::FunctionDecl|SyntaxKind::NamespaceDecl|SyntaxKind::BindingDecl|SyntaxKind::ExternDecl=>true,
                SyntaxKind::Item=>node.children().all(|item|matches!(item.kind(),SyntaxKind::FunctionDecl|SyntaxKind::NamespaceDecl|SyntaxKind::TopLevelItem|SyntaxKind::BindingDecl|SyntaxKind::ExternDecl)),
                _=>false,
            }) {return Err("unsupported initializer or declaration in imported Check module".into());}
            graph.push((derive_scalar_declarations_from_cst(&authored.result().canonical_root),(*edges).clone()));
        }
        let checked = crate::prepare_scalar_project(
            graph, initialization_order,
            crate::ScalarPreparationInputs { target_layout: layout },
        );
        let checked = match checked {
            Ok(checked) => checked,
            Err(error) => return Ok(NativeCheckProgress::Complete(NativeCheckReport::from_ordered(
                error.into_ordered_diagnostics().into_iter().map(NativeCheckEntry::Diagnostic).collect()
            ))),
        };
        let modules=&checked.project().modules;
        let owner = |module:usize,range:ByteSpan| SourceSpan::new(modules[module].source.clone(),range);
        let facts:Vec<_>=(0..modules.len()).map(|module|checked.initializer_facts(module))
            .collect::<Result<_,_>>().map_err(|e|format!("Check initialization facts: {e:?}"))?;
        let order=initializer_items(modules,initializers)?;
        let mut closed_functions = BTreeMap::new();
        let mut package_roots=Vec::new();
        let reached=std::cell::RefCell::new(std::collections::BTreeSet::new());
        for (module,prepared) in modules.iter().enumerate() {
        for (index,item) in prepared.items.iter().enumerate() {
            let ScalarItem::Function(function) = item else { continue };
            let ScalarType::Callable { parameters, outputs } = &function.signature else { return Err("expected Check function signature".into()); };
            if parameters.iter().any(|ty| *ty!=ScalarType::Bool) || !function.generic_parameters.is_empty() || !function.overload_arms.is_empty()
                || outputs.outputs.len()!=1 || outputs.outputs[0].ty!=ScalarType::Bool || function.body.unsafe_context
            { return Err("unsupported Check function body or signature".into()); }
            let nodes=checked.bind_callable_body_call_nodes(module,index,None,&function.body)?;
            let returned=nodes.checked_boolean_return(&function.body).ok_or("missing prepared Boolean return slot")?;
            let formals=(0..parameters.len()).map(|ordinal| {
                let (identity,ty)=nodes.checked_formal_identity(ordinal).ok_or("missing prepared Check formal")?;
                if *ty!=ScalarType::Bool {return Err("unsupported prepared Check formal type");}
                Ok(identity)
            }).collect::<Result<Vec<_>,_>>()?;
            let instructions=prepare_body_steps(&nodes,returned.statements)?;
            if prepared.source.package==cst.source.package {package_roots.push((module,function));}
            closed_functions.insert((module,function.name_span.start,function.name_span.end),(formals,returned.output,nodes,instructions));
        }
        }
        let evaluate_call = |initializer:usize,expression:&Expr, frame:Option<FunctionKey>, arity:usize| -> Result<CallBody<'_>,Fault> {
            let (source,span) = if let Some(frame)=frame {
                let nodes=&closed_functions.get(&frame).ok_or("missing Check caller")?.2;
                let crate::scalar::ResolvedCallTarget::ModuleCallable {source,declaration_span,concrete:crate::scalar::ConcreteCallSelection::Declaration} = nodes.target(expression)? else {
                    return Err("unsupported prepared nested Check call target".into());
                };
                (source,*declaration_span)
            } else {
                let call=facts[initializer].checked_direct_call(expression).map_err(|e| format!("Check call resolution: {e:?}"))?;
                if call.parameters.len()!=arity || call.parameters.iter().any(|ty| *ty != ScalarType::Bool)
                    || call.outputs.len()!=1 || call.outputs[0].ty!=ScalarType::Bool
                { return Err("unsupported Check call target".into()); }
                (&call.declaration.source,call.declaration.range)
            };
            let module=modules.iter().position(|module| &module.source==source).ok_or("prepared call points to an unselected module")?;
            let key=(module,span.start,span.end);
            let (parameters,body,_,prefix) = closed_functions.get(&key).ok_or("unsupported prepared Check declaration")?;
            if parameters.len() != arity { return Err("Check declaration arity mismatch".into()); }
            reached.borrow_mut().insert(key);
            Ok(CallBody { key, parameters, body, prefix })
        };
        let lexical_name=|frame:FunctionKey,expression:&Expr| -> Result<crate::scalar::ReferenceBindingId,Fault>{
            let nodes=&closed_functions.get(&frame).ok_or("missing prepared Check body for a lexical value")?.2;
            let Some(identity)=nodes.checked_lexical_use(expression)
                else {return Err("unsupported prepared callable name (expected lexical storage)".into());};
            Ok(identity.clone())
        };
        let conditional=|module:usize,frame:Option<FunctionKey>,expression| -> Result<PreparedBranchChoice<'_>,Fault>{
            let (view,nodes)=if let Some(frame)=frame {
                let nodes=&closed_functions.get(&frame).ok_or("missing typed condition owner")?.2;
                (nodes.checked_boolean_conditional(expression),Some(nodes))
            } else {
                (facts[module].checked_boolean_conditional(expression),None)
            };
            let view=view.ok_or("missing prepared Boolean condition or return position")?;
            let steps=|prefix| -> Result<Vec<PreparedBodyStep<'_>>,Fault>{
                if let Some(nodes)=nodes {prepare_body_steps(nodes,prefix)}
                else if prefix.is_empty() {Ok(Vec::new())}
                else {Err("unsupported initializer conditional statements".into())}
            };
            Ok(PreparedBranchChoice {
                condition:view.condition,
                yes:(view.yes.output,steps(view.yes.statements)?),
                no:(view.no.output,steps(view.no.statements)?),
            })
        };
        let typed_items=|| modules.iter().enumerate().flat_map(|(module,prepared)|
            prepared.items.iter().map(move |item|(module,item)));
        let symbolic_inputs:Vec<_>=typed_items().filter_map(|(module,item)| match item {
            ScalarItem::Binding(binding) if facts[module].checked_external_scalar(&binding.value,&ScalarType::Bool) => Some((module,binding.name.as_str())),
            _=>None,
        }).collect();
        let numeric_names:Vec<_>=typed_items().filter_map(|(module,item)| match item {
            ScalarItem::Binding(binding) if binding.declared_type==ScalarType::U32
                && facts[module].checked_external_scalar(&binding.value,&ScalarType::U32) => Some((module,binding.name.as_str())),
            _=>None,
        }).collect();
        let origins:BTreeMap<_,_>=typed_items().filter_map(|(module,item)| match item {
            ScalarItem::Binding(binding) => Some(((module,binding.name.as_str()),owner(module,binding.name_span))),
            _=>None,
        }).collect();
        let mut cuts=std::collections::BTreeSet::from([0u32]);
        let mut tested_worlds=std::collections::BTreeSet::new();
        let mut choices=vec![false;symbolic_inputs.len()];
        let mut results=BTreeMap::<(usize,u32,u32),ObservedObligation>::new();
        let mut call_values=BTreeMap::new();
        loop {
        let before=cuts.len();
        for samples in ordered_worlds(&cuts,numeric_names.len()) {
        if tested_worlds.insert(samples.clone()) {
        let world:BTreeMap<_,_>=numeric_names.iter().copied().zip(samples).collect();
        choices.fill(false);
        loop {
        let values:BTreeMap<_,_>=symbolic_inputs.iter().copied().zip(choices.iter().copied()).collect();
        let mut initialized=std::collections::HashMap::new();
        let mut witness=BTreeMap::new();
        let mut locals_by_module=vec![BTreeMap::new();modules.len()];
        let mut numeric_by_module=vec![BTreeMap::new();modules.len()];
        for (position,&(initializer,item)) in order.iter().enumerate() {
            let loc=|span|owner(initializer,span);
            let resolve_call=|expr:&Expr,frame,arity|evaluate_call(initializer,expr,frame,arity);
            let locals=&mut locals_by_module[initializer];
            let numeric_live=&mut numeric_by_module[initializer];
            let mut called_observations=Vec::new();
            let resolve_member=|expr:&Expr| {
                let declaration=facts[initializer].checked_bool_module_member(expr)
                    .map_err(|e|format!("prepared Check member: {e:?}"))?;
                initialized.get(declaration).copied().ok_or_else(||"module binding is not yet initialized".into())
            };
            let (result,outer)=match item {
                ScalarItem::Binding(binding)=>{
                    let key=(initializer,binding.name.as_str());
                    if let Some(&sample)=world.get(&key).filter(|_|binding.declared_type==ScalarType::U32) {
                        if numeric_live.contains_key(binding.name.as_str())||binding.is_allocation||binding.receivers.len()!=1||locals.contains_key(binding.name.as_str()){
                            return Err("invalid symbolic numeric binding".into());
                        }
                        numeric_live.insert(binding.name.as_str(),sample);
                        witness.insert(key,(origins[&key].clone(),u64::from(sample)));
                        continue;
                    }
                    if binding.is_allocation||binding.receivers.len()!=1||binding.declared_type!=ScalarType::Bool
                        ||binding.name=="core"||world.contains_key(&key)||locals.contains_key(binding.name.as_str()){
                        return Err("unsupported or duplicate Check binding".into());
                    }
                    let value=if let Some(value)=values.get(&key){Some(*value)}else{
                        closed_bool(&binding.value,locals,&resolve_call,numeric_live,&mut cuts,&mut call_values,None,&mut called_observations,&resolve_member,&lexical_name,&|frame,expr|conditional(initializer,frame,expr))?
                    };
                    if let Some(value)=value {
                        initialized.insert(loc(binding.name_span),value);
                        locals.insert(binding.name.as_str(),value);
                        if values.contains_key(&key){witness.insert(key,(origins[&key].clone(),u64::from(value)));}
                    }
                    (value,None)
                }
                ScalarItem::Executable(ScalarBlockItem::Expression(expression @ Expr::Call{arguments,type_arguments,span,..}))=>{
                    if !type_arguments.is_empty(){return Err("generic Check call lowering not implemented".into());}
                    let kind=facts[initializer].checked_initializer_obligation(expression)
                        .map_err(|error|format!("prepared initializer obligation: {error:?}"))?;
                    let [condition,Expr::StructLiteral{fields,..}]=arguments.as_slice() else {return Err("expected checked initializer predicate and output".into());};
                    let value=closed_bool(condition,locals,&resolve_call,numeric_live,&mut cuts,&mut call_values,None,&mut called_observations,&resolve_member,&lexical_name,&|frame,expr|conditional(initializer,frame,expr))?;
                    (value,value.map(|v|(initializer,kind,*span,fields.as_slice(),v)))
                }
                _=>return Err("expected a checked initializer statement".into()),
            };
            let mut pruned=result.is_none();
            for (sequence,(module,kind,span,fields,verdict)) in called_observations.into_iter().chain(outer).enumerate(){
                if matches!(kind,ObligationKind::Narrow)&&!verdict{pruned=true;}
                let loc=|span|owner(module,span);
                merge_obligation(&mut results,(module,span.start,span.end),(position,sequence),
                    TypedObligation{kind,predicate:verdict,origin:loc(span),output:lower_effects(fields,&loc)?},
                    ||witness.values().cloned().collect());
            }
            if pruned{break;}
        }
        // Exhaust the exact finite boolean universe without an integer-width ceiling.
        let Some(next)=choices.iter().position(|choice| !choice) else {break};
        choices[..next].fill(false);
        choices[next]=true;
        }
        }
        }
        if cuts.len()==before {break;}
        }
        if self.package {
            let main_reached=reached.borrow().clone();
            for (root_pos,(module,function)) in package_roots.into_iter().enumerate() {
                let key=(module,function.name_span.start,function.name_span.end);
                if main_reached.contains(&key) {continue;}
                let (parameters,tail,_,prefix)=closed_functions.get(&key).ok_or("missing prepared package root")?;
                let mut symbolic=vec![false;parameters.len()];
                loop {
                    let locals:BTreeMap<_,_>=parameters.iter().cloned().zip(symbolic.iter().copied()).collect();
                    let mut observations=Vec::new();
                    closed_bool(tail,&BTreeMap::new(),&|expr,frame,arity|evaluate_call(module,expr,frame,arity),&BTreeMap::new(),&mut cuts,&mut call_values,Some((key,prefix,locals)),&mut observations,&|_|Err("external member in symbolic function root unsupported".into()),&lexical_name,&|frame,expr|conditional(module,frame,expr))?;
                    for (sequence,(observation_module,kind,span,fields,verdict)) in observations.into_iter().enumerate() {
                        let loc=|span|owner(observation_module,span);
                        merge_obligation(&mut results,(observation_module,span.start,span.end),(order.len()+root_pos,sequence),
                            TypedObligation{kind,predicate:verdict,origin:loc(span),output:lower_effects(fields,&loc)?},
                            ||function.parameter_spans.iter().zip(&symbolic)
                                .map(|(span,value)|(owner(module,*span),u64::from(*value))).collect());
                    }
                    let Some(next)=symbolic.iter().position(|x| !x) else {break};
                    symbolic[..next].fill(false);
                    symbolic[next]=true;
                }
            }
        }
        let mut observed:Vec<_>=results.into_iter().collect();
        observed.sort_by_key(|(key,row)|(row.order,*key));
        let entries=observed.into_iter().flat_map(|(_,ObservedObligation{obligation,any_true,witness,..})| {
            let report=match obligation.kind {ObligationKind::Require=>!obligation.predicate,
                ObligationKind::Narrow=>!any_true, _=>false};
            let mut entries=Vec::new();
            if report {
                if let Some(owned)=witness.filter(|witness|!witness.is_empty()) {
                    entries.push(NativeCheckEntry::Evidence { origin:obligation.origin.clone(), owned });
                }
                entries.push(NativeCheckEntry::Effects {origin:obligation.origin,deferred:obligation.output});
            }
            entries
        }).collect();
        Ok(NativeCheckProgress::Complete(NativeCheckReport::from_ordered(entries)))
    }
}

// Lower and evaluate pure closed boolean operators with an explicit stack.
// Both operands must still type as bool even when one operand decides the value.
struct ObservedObligation {
    obligation:TypedObligation,
    any_true:bool,
    witness:Option<Vec<(SourceSpan,u64)>>,
    order:(usize,usize),
}

fn merge_obligation(
    rows:&mut BTreeMap<(usize,u32,u32),ObservedObligation>,key:(usize,u32,u32),order:(usize,usize),
    obligation:TypedObligation,witness:impl FnOnce()->Vec<(SourceSpan,u64)>,
) {
    let predicate=obligation.predicate;
    let row=rows.entry(key).or_insert(ObservedObligation{obligation,any_true:false,witness:None,order});
    row.order=row.order.min(order);
    row.obligation.predicate&=predicate;
    row.any_true|=predicate;
    if !predicate&&row.witness.is_none(){row.witness=Some(witness());}
}

/// Use verified typed namespace edges at their authored occurrence. Do not
/// initialize a dependency before statements that precede its first import.
fn initializer_items<'a>(modules:&'a [crate::ScalarModule],roots:&[usize])->Result<Vec<(usize,&'a ScalarItem)>,Fault>{
    let mut seen=std::collections::HashSet::new();
    let mut agenda=roots.iter().rev().map(|root|(*root,0usize,true)).collect::<Vec<_>>();
    let mut schedule=Vec::new();
    while let Some((module,index,root))=agenda.pop(){
        if root&&!seen.insert(module){continue;}
        let Some(item)=modules[module].items.get(index) else {continue;};
        agenda.push((module,index+1,false));
        match item {
            ScalarItem::Namespace(namespace)=>{
                let edge=modules[module].namespace_bindings.iter()
                    .find(|edge| edge.span==namespace.span&&edge.binding==namespace.binding)
                    .ok_or("missing prepared initializer namespace occurrence")?;
                let target=modules.iter().position(|module|module.source==edge.target)
                    .ok_or("prepared initializer namespace points outside selected graph")?;
                if seen.insert(target){agenda.push((target,0,false));}
            }
            ScalarItem::Function(_)|ScalarItem::Extern(_)=>{},
            _=>schedule.push((module,item)),
        }
    }
    Ok(schedule)
}

fn lower_effects(fields:&[crate::ScalarStructLiteralField],loc:&impl Fn(ByteSpan)->SourceSpan)->Result<DeferredCheckEffects,Fault> {
            let (mut stdout,mut stderr,mut code,mut files)=(None,None,None,None);
            for field in fields {
                match (field.name.as_ref(), &field.value) {
                    ("stdout",Expr::Utf8{value,span}) if stdout.is_none() => stdout=Some((value.clone(),loc(*span))),
                    ("stderr",Expr::Utf8{value,span}) if stderr.is_none() => stderr=Some((value.clone(),loc(*span))),
                    ("code",Expr::Integer{value,span}) if code.is_none() => code=Some((u8::try_from(value).map_err(|_|"Check status outside byte range")?,loc(*span))),
                    ("files",Expr::ArrayLiteral{elements,span}) if files.is_none() => files=Some((output_files(elements,&loc)?,loc(*span))),
                    _ => return Err(format!("unhandled, duplicate or mistyped Check effect {}",field.name).into()),
                }
            }
            let ((stdout,out),(stderr,err),(code,status),(files,file))=(stdout.ok_or("missing stdout")?,stderr.ok_or("missing stderr")?,code.ok_or("missing code")?,files.ok_or("missing files")?);
    Ok(DeferredCheckEffects {stdout,stderr,code:code.into(),files,stdout_span:Some(out),stderr_span:Some(err),code_span:Some(status),files_span:Some(file)})
}

/// Each region stores the ordered equality classes of inputs assigned to
/// it. Extend by tying with an existing class or inserting a new rank,
/// never by shifting a set of representatives inside the same region.
fn ordered_worlds(cuts:&std::collections::BTreeSet<u32>, input_count:usize) -> impl Iterator<Item=Vec<u32>> {
    let mut bounds=cuts.iter().copied().peekable();
    let mut regions=Vec::new();
    while let Some(lower)=bounds.next() {
        let upper=bounds.peek().map_or(1u64<<32,|x|u64::from(*x));
        regions.push((lower,upper-u64::from(lower)));
    }
    let mut stack=vec![(Vec::<(usize,u32)>::new(),vec![0u64;regions.len()])];
    std::iter::from_fn(move || {
        while let Some((assigned,occupied))=stack.pop() {
            if assigned.len()==input_count {
                return Some(assigned.iter().map(|&(region,rank)|regions[region].0+rank).collect());
            }
            for (region,&(_,width)) in regions.iter().enumerate().rev() {
                let count=occupied[region];
                if count<width {
                    for rank in (0..=count).rev() {
                        let rank=rank as u32;
                        let mut new=assigned.clone();
                        for (r,k) in &mut new {if *r==region && *k>=rank {*k+=1;}}
                        new.push((region,rank));
                        let mut used=occupied.clone();
                        used[region]+=1;
                        stack.push((new,used));
                    }
                }
                for rank in (0..count).rev() {
                    let mut new=assigned.clone();
                    new.push((region,rank as u32));
                    stack.push((new,occupied.clone()));
                }
            }
        }
        None
    })
}

type FunctionKey = (usize,u32,u32);
fn prepare_body_steps<'a>(
    nodes:&crate::scalar::control::CallableBodyCallNodes<'a>,prefix:&'a [ScalarBlockItem],
)->Result<Vec<PreparedBodyStep<'a>>,Fault>{
    let mut instructions=Vec::with_capacity(prefix.len());
    for item in prefix {
        match item {
            ScalarBlockItem::LocalBinding(binding)=>{
                let (identity,ty)=nodes.checked_local_install(binding).ok_or("missing ordinary typed local install")?;
                if *ty!=ScalarType::Bool {return Err("unsupported prepared Check local type".into());}
                instructions.push(PreparedBodyStep::Install(identity,&binding.value));
            }
            ScalarBlockItem::Expression(expression @ Expr::Call {arguments,span,..})=>{
                if nodes.final_output(expression).is_some() {
                    return Err("Check body obligation unexpectedly owns a final output".into());
                }
                let crate::scalar::ResolvedCallTarget::Core(kind @ (ObligationKind::Require|ObligationKind::Narrow)) = nodes.target(expression)?
                    else {return Err("prepared Check obligation has a non-core destination".into());};
                let [condition,Expr::StructLiteral { fields,.. }]=arguments.as_slice()
                    else {return Err("missing typed body obligation input".into());};
                instructions.push(PreparedBodyStep::Obligation(*kind,*span,fields,condition));
            }
            _=>return Err("unsupported statements in Check function body".into()),
        }
    }
    Ok(instructions)
}

struct PreparedBranchChoice<'a> {
    condition:&'a Expr,
    yes:(&'a Expr,Vec<PreparedBodyStep<'a>>),
    no:(&'a Expr,Vec<PreparedBodyStep<'a>>),
}

#[derive(Clone)]
enum PreparedBodyStep<'a> {
    Install(crate::scalar::ReferenceBindingId,&'a Expr),
    Obligation(ObligationKind,ByteSpan,&'a [crate::ScalarStructLiteralField],&'a Expr),
}
struct CallBody<'a> { key:FunctionKey, parameters:&'a [crate::scalar::ReferenceBindingId], body:&'a Expr, prefix:&'a [PreparedBodyStep<'a>] }

type CallObservation<'a>=(usize,ObligationKind,ByteSpan,&'a [crate::ScalarStructLiteralField],bool);

fn closed_bool<'a>(expression:&'a Expr, locals:&BTreeMap<&'a str,bool>,
    resolve_call:&impl Fn(&'a Expr, Option<FunctionKey>,usize)->Result<CallBody<'a>,Fault>, numeric:&BTreeMap<&str,u32>, cuts:&mut std::collections::BTreeSet<u32>, call_values:&mut BTreeMap<(FunctionKey,Vec<bool>),bool>,
    initial:Option<(FunctionKey,&'a [PreparedBodyStep<'a>],BTreeMap<crate::scalar::ReferenceBindingId,bool>)>,
    observations:&mut Vec<CallObservation<'a>>, member:&impl Fn(&Expr)->Result<bool,Fault>,
    lexical_name:&impl Fn(FunctionKey,&Expr)->Result<crate::scalar::ReferenceBindingId,Fault>,
    conditional:&impl Fn(Option<FunctionKey>,&'a Expr)->Result<PreparedBranchChoice<'a>,Fault>,
) -> Result<Option<bool>,Fault> {
    use crate::scalar::{BinaryOperator as B,UnaryOperator as U};
    enum Step<'a> { Visit(&'a Expr), Not, Binary(&'a B), Call(&'a Expr,usize), Return(usize,usize), Body(std::vec::IntoIter<PreparedBodyStep<'a>>), Install(crate::scalar::ReferenceBindingId), Observe(ObligationKind,ByteSpan,&'a [crate::ScalarStructLiteralField]), Choose(PreparedBranchChoice<'a>) }
    let mut agenda=vec![Step::Visit(expression)];
    let mut values=Vec::new();
    let mut frames=vec![(None, BTreeMap::new(), Vec::new())];
    if let Some((key,body,bindings))=initial {
        frames[0]=(Some(key),bindings,Vec::new());
        agenda.push(Step::Body(body.to_vec().into_iter()));
    }
    let mut active=std::collections::BTreeSet::new();
    while let Some(step)=agenda.pop() {
        match step {
            Step::Visit(call @ Expr::Call{arguments,..})=>{
                agenda.push(Step::Call(call,arguments.len()));
                agenda.extend(arguments.iter().rev().map(Step::Visit));
            }
            Step::Call(call,arity)=>{
                let start=values.len().checked_sub(arity).ok_or("missing typed call argument")?;
                let body=resolve_call(call,frames.last().ok_or("missing Check caller")?.0,arity)?;
                let arguments=values.split_off(start);
                let invocation=(body.key,arguments.clone());
                if let Some(value)=call_values.get(&invocation).copied() {
                    values.push(value);
                    continue;
                }
                if !active.insert(invocation) {
                    return Err("recursive Check call repeated the same concrete input; recursive analysis is not implemented".into());
                }
                let locals=body.parameters.iter().cloned().zip(arguments.iter().copied()).collect();
                frames.push((Some(body.key),locals,arguments));
                agenda.extend([Step::Return(start,observations.len()),Step::Visit(body.body),Step::Body(body.prefix.to_vec().into_iter())]);
            }
            Step::Return(start,before)=>{
                let (key,_,arguments)=frames.pop().ok_or("missing Check return frame")?;
                let invocation=(key.ok_or("cannot return from the source root")?,arguments);
                active.remove(&invocation);
                if values.len()!=start+1 { return Err("invalid checked return stack".into()); }
                if observations.len()==before {call_values.insert(invocation,values[start]);}
            }
            Step::Body(mut instructions)=>{
                let Some(first)=instructions.next() else {continue;};
                agenda.push(Step::Body(instructions));
                match first {
                    PreparedBodyStep::Install(identity,value)=>{
                        agenda.extend([Step::Install(identity),Step::Visit(value)]);
                    }
                    PreparedBodyStep::Obligation(kind,span,fields,condition)=>{
                        agenda.extend([Step::Observe(kind,span,fields),Step::Visit(condition)]);
                    }
                }
            }
            Step::Install(identity)=>{
                let value=values.pop().ok_or("missing typed Check local initializer")?;
                let frame=frames.last_mut().ok_or("missing typed Check local frame")?;
                if frame.1.insert(identity,value).is_some(){return Err("duplicate prepared local identity".into());}
            }
            Step::Observe(kind,span,fields)=>{
                let value=values.pop().ok_or("missing Check body predicate")?;
                let module=frames.last().and_then(|frame|frame.0).ok_or("missing Check observation owner")?.0;
                observations.push((module,kind,span,fields,value));
                if matches!(kind,ObligationKind::Narrow) && !value {return Ok(None);}
            }
            Step::Visit(expression @ Expr::If{..})=>{
                let view=conditional(frames.last().and_then(|frame|frame.0),expression)?;
                let condition=view.condition;
                agenda.extend([Step::Choose(view),Step::Visit(condition)]);
            }
            Step::Choose(view)=>{
                let condition=values.pop().ok_or("missing prepared branch condition")?;
                let (output,steps)=if condition {view.yes} else {view.no};
                agenda.extend([Step::Visit(output),Step::Body(steps.into_iter())]);
            }
            Step::Visit(expr @ Expr::Member{..}) if frames.last().is_some_and(|f|f.0.is_none())=>values.push(member(expr)?),
            Step::Visit(expr @ Expr::Name{name,..})=>{
                let frame=frames.last().ok_or("missing typed Check lexical frame")?;
                let value=if let Some(key)=frame.0 {
                    frame.1.get(&lexical_name(key,expr)?)
                } else {locals.get(name.as_str())};
                values.push(*value.ok_or("unknown Check boolean binding")?);
            }
            Step::Visit(Expr::Boolean{value,..})=>values.push(*value),
            Step::Visit(Expr::Unary{operator:U::LogicalNot,operand,..})=>{agenda.push(Step::Not);agenda.push(Step::Visit(operand));}
            Step::Visit(Expr::Binary{operator,left,right,..})=>{
                // Source-only scalar binding. A function parameter with the same spelling
                // is a different value and never reads this partition.
                let relation = if frames.len()==1 {
                    match (left.as_ref(),right.as_ref()) {
                        (Expr::Name{name:l,..},Expr::Name{name:r,..}) =>
                            numeric.get(l.as_str()).zip(numeric.get(r.as_str())).map(|(&l,&r)|(l,r)),
                        (Expr::Name{name,..}, Expr::Integer{value,..}) | (Expr::Integer{value,..},Expr::Name{name,..}) =>
                            if let Some(&sample)=numeric.get(name.as_str()) {
                                let threshold=u32::try_from(value).map_err(|_|"Check u32 threshold outside its type")?;
                                cuts.insert(threshold);
                                if let Some(after)=threshold.checked_add(1) {cuts.insert(after);}
                                Some(if matches!(left.as_ref(),Expr::Integer{..}) {(threshold,sample)} else {(sample,threshold)})
                            } else {None},
                        _=>None,
                    }
                } else {None};
                if let Some((l,r))=relation {
                    values.push(match operator {
                        B::Equal=>l==r,B::NotEqual=>l!=r,B::Less=>l<r,B::LessEqual=>l<=r,
                        B::Greater=>l>r,B::GreaterEqual=>l>=r,
                        _=>return Err("unsupported arithmetic over symbolic Check input".into()),
                    });
                } else if matches!(operator,B::And|B::Or|B::Equal|B::NotEqual) {
                    agenda.extend([Step::Binary(operator),Step::Visit(right),Step::Visit(left)]);
                } else { return Err("unsupported Check relation".into()); }
            }
            Step::Visit(_)=>return Err("unsupported or non-boolean Check predicate".into()),
            Step::Not=>{let v=values.pop().ok_or("missing bool operand")?; values.push(!v);}
            Step::Binary(op)=>{
                let r=values.pop().ok_or("missing rhs")?;
                let l=values.pop().ok_or("missing lhs")?;
                values.push(match op {B::And=>l&&r,B::Or=>l||r,B::Equal=>l==r,B::NotEqual=>l!=r,_=>unreachable!()});
            }
        }
    }
    values.pop().map(Some).ok_or_else(||"missing Check truth value".into())
}

/// Resolve contextual shapes and all authored child expressions before emitting
/// any checked-occurrence receipt. None of these types has a runtime value.
pub(crate) fn type_check_output(record: &Expr, mut record_type: impl FnMut(&Expr, &ScalarType)) -> Result<(), Fault> {
    fn collect<'a>(value: &'a Expr, file: bool, rows: &mut Vec<(&'a Expr, ScalarType)>) -> Result<(), Fault> {
        let Expr::StructLiteral { fields, .. } = value else { return Err("expected Check output record".into()); };
        let mut labels = std::collections::BTreeSet::new();
        for field in fields {
            let label = field.name.as_ref();
            if !labels.insert(label) { return Err("duplicate Check output field".into()); }
            let expression = &field.value;
            let ty = match (file, label, expression) {
                (false, "stdout" | "stderr", Expr::Utf8 { .. }) |
                (true, "path" | "text", Expr::Utf8 { .. }) => ScalarType::CheckUtf8,
                (true, "state", _) => state_scalar(expression)?.0,
                (false, "code", Expr::Integer { value, .. }) => {
                    u8::try_from(value).map_err(|_| "Check status outside byte range")?;
                    ScalarType::U8
                }
                (false, "files", Expr::ArrayLiteral { elements, span }) => {
                    for element in elements { collect(element, true, rows)?; }
                    ScalarType::Array { element: Box::new(ScalarType::CheckFile),
                        length: elements.len().try_into()?, length_span: *span, span: *span }
                }
                _ => return Err(format!("unknown, unimplemented or mistyped Check output field {label}").into()),
            };
            rows.push((expression, ty));
        }
        let required: &[&str] = if file { &["path"] } else { &["stdout", "stderr", "code", "files"] };
        if file && labels.contains("state") == labels.contains("text") { return Err("Check file requires exactly one of state or text".into()); }
        if !required.iter().all(|name| labels.contains(name)) { return Err("missing required Check output field".into()); }
        rows.push((value, if file { ScalarType::CheckFile } else { ScalarType::CheckOutput }));
        Ok(())
    }
    let mut rows = Vec::new();
    collect(record, false, &mut rows)?;
    for (expression, ty) in rows { record_type(expression, &ty); }
    Ok(())
}

fn state_scalar(expression: &Expr) -> Result<(ScalarType, serde_json::Value), Fault> {
    Ok(match expression {
        Expr::Boolean { value, .. } => (ScalarType::Bool, serde_json::json!({"type":{"kind":"bool"},"value":value})),
        Expr::Integer { value, .. } => {
            let exact=i32::try_from(value).map_err(|_| "structured Check i32 literal outside range")?;
            (ScalarType::I32, serde_json::json!({"type":{"kind":"i32"},"value":exact}))
        }
        _ => return Err("structured Check state requires a supported closed scalar".into()),
    })
}

fn output_files(elements:&[Expr],loc:&impl Fn(wosy_syntax::ByteSpan)->SourceSpan)->Result<Vec<DeferredCheckFile>,Fault>{
    elements.iter().map(|element| {
        let Expr::StructLiteral {fields,..}=element else {return Err("Check file requires an output record".into())};
        let (mut path,mut text)=(None,None);
        for field in fields {
            match (field.name.as_ref(),&field.value) {
                ("path",Expr::Utf8{value,span}) if path.is_none()=>path=Some((String::from_utf8(value.clone())?,loc(*span))),
                ("text",Expr::Utf8{value,span}) if text.is_none()=>text=Some((value.clone(),loc(*span))),
                ("state",value) if text.is_none()=> {
                    let (_, json)=state_scalar(value)?;
                    text=Some((serde_json::to_vec(&json)?,loc(crate::scalar::span_of(value))));
                }
                _=>return Err("duplicate, mistyped, or unknown Check file field".into()),
            }
        }
        let (path,path_span)=path.ok_or("missing file path")?;
        let (bytes,bytes_span)=text.ok_or("missing file content")?;
        Ok(DeferredCheckFile {path,bytes,path_span:Some(path_span),bytes_span:Some(bytes_span)})
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn numeric_snapshot_retains_source_owned_witness_and_one_world_per_order() {
        let cuts=std::collections::BTreeSet::from([0]);
        assert_eq!(ordered_worlds(&cuts,3).collect::<std::collections::BTreeSet<_>>().len(),13);
        let text=r#"%%start
bridge = extern wasm "probe" { u32() sample; };
u32 first = bridge.sample();
u32 second = bridge.sample();
core.require(first <= second, { .stdout = ""; .stderr = ""; .code = 19; .files = []; });
%%end"#;
        for layout in [ScalarTargetLayout::NATIVE64,ScalarTargetLayout::WASM32] {
            let owner=SourceIdentity::new("p".into(),"p".into(),"main.w".into(),"fixture".into());
            let parsed=wosy_syntax::parse_with_snapshot(owner.clone(),text.to_owned(),&[]);
            let shape=wosy_syntax::main_flow_semantic_shape(&parsed).unwrap();
            let source=NativeMainFlowSource{parsed,layout,profile:"test".into(),categories:Box::default(),graph:vec![],entry_bindings:vec![],initialization_order:vec![owner.clone()],shape};
            let NativeCheckProgress::Complete(report)=StraightLineCheck::new([0;32]).check(&source,None).unwrap() else {panic!("missing verdict")};
            let [NativeCheckEntry::Evidence{owned,..},NativeCheckEntry::Effects{..}]=report.ordered() else {panic!("expected one authored counterexample")};
            let witness:BTreeMap<_,_>=owned.iter().map(|(span,value)| {
                assert_eq!(span.source,owner);
                (&text[span.range.start as usize..span.range.end as usize],*value)
            }).collect();
            assert_eq!(witness,BTreeMap::from([("first",1),("second",0)]));
        }
    }

    #[test]
    fn actual_authored_obligations() {
        for target in [ScalarTargetLayout::NATIVE64,ScalarTargetLayout::WASM32] {
            for (predicate,expected) in [("true",0),("false",1)] {
                let text = format!("%%start\ncore.require({predicate}, {{ .stdout = \"observed\"; .stderr = \"\"; .code = 19; .files = []; }});\n%%end\n");
                let owner=SourceIdentity::new("p".into(),"p".into(),"main.w".into(),"fixture".into());
                let fresh=wosy_syntax::parse_with_snapshot(owner.clone(),text.clone(),&[]);
                let shape=wosy_syntax::main_flow_semantic_shape(&fresh).unwrap();
                let source=NativeMainFlowSource { parsed:fresh, layout:target, profile:"test".into(), categories:Box::default(), graph:vec![],entry_bindings:vec![],initialization_order:vec![owner.clone()],shape };
                let NativeCheckProgress::Complete(report)=StraightLineCheck::new([0;32]).check(&source,None).unwrap() else {panic!("missing verdict")};
                assert!(source.admits(&report));
                assert_eq!(report.ordered().len(),expected);
                if expected!=0 { let NativeCheckEntry::Effects { deferred,.. }=&report.ordered()[0] else {panic!("no effects")}; assert_eq!(deferred.stdout,b"observed"); assert_eq!(deferred.code,19.into()); }
            }
        }
    }
}
