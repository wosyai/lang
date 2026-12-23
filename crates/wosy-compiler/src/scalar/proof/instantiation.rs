//! On-demand proof typing belongs to Prepare, not to symbolic execution.
//! An instance uses the existing retained proof syntax and semantic identity
//! of its selected callable. The resulting terms and regions are immutable.
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex, OnceLock};

use super::{PreparedProofRegion, TypedProofForBinding, header_plan, typing};
use super::super::{
    Diagnostic, PreparedProofInput, PreparedScalarProject, ScalarDeclarationEnvironment, ScalarOutput,
    ScalarOutputSequence, ScalarOverloadEnvironment, ScalarProject, ScalarType,
    SemanticBodyId, SemanticExecutionAddress, SemanticInstanceId, SemanticLookup, SemanticModuleId, SemanticPrimitive, SemanticTemplateId, SemanticType,
    infer_overload_substitutions, reference, semantic::SemanticModuleIndex, substitute_type,
};
use wosy_syntax::{ByteSpan, SourceIdentity};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreparedProofInstantiationError {
    /// The declaration or exact callable identity is not in this snapshot.
    WrongTarget,
    /// Eager material already exists; use the ordinary prepared plan.
    AlreadyPrepared,
    /// This signature cannot bind the authored input/output positions.
    IncompatibleHeader,
    /// The selected executable type could not be resolved in this Prepare.
    Unavailable,
    Diagnostics(Vec<Diagnostic>),
}

#[derive(PartialEq)]
enum ProofTypingSubject {
    Instance,
    EagerInstance,
    ParametricTemplate(SemanticTemplateId),
}

pub struct PreparedProofInstance {
    pub(in crate::scalar) module: SemanticModuleId,
    pub(in crate::scalar) proof: String,
    pub(in crate::scalar) source: SourceIdentity,
    snapshot: Arc<()>,
    binding: TypedProofForBinding,
    typing_subject: ProofTypingSubject,
    pub(in crate::scalar) regions: super::region::ProofRegionTable,
}

impl PartialEq for PreparedProofInstance {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.snapshot, &other.snapshot)
            && self.module == other.module && self.proof == other.proof && self.source == other.source
            && self.binding == other.binding && self.typing_subject == other.typing_subject
            && self.regions == other.regions
    }
}

impl PreparedProofInstance {
    pub(in crate::scalar) fn matches_prepared(&self, prepared: &PreparedScalarProject) -> bool {
        Arc::ptr_eq(&self.snapshot, prepared.live_snapshot_token())
    }


    pub fn binding(&self) -> &TypedProofForBinding { &self.binding }
    pub fn address(&self, ordinal: usize) -> Option<SemanticExecutionAddress> {
        self.region(ordinal)?;
        let module = self.module.clone();
        let proof = self.proof.clone();
        Some(match &self.typing_subject {
            ProofTypingSubject::EagerInstance => SemanticExecutionAddress::ProofTerm { module, proof, ordinal },
            ProofTypingSubject::Instance =>
                SemanticExecutionAddress::InstantiatedProofTerm { module, proof, instance: self.binding.instance.as_ref()?.clone(), ordinal },
            ProofTypingSubject::ParametricTemplate(template) =>
                SemanticExecutionAddress::ParametricProofTerm { module, proof, template: template.clone(), ordinal },
        })
    }
    pub fn inputs(&self, ordinal: usize) -> Option<&[PreparedProofInput]> {
        self.region(ordinal).map(|region| region.parameters.as_slice())
    }
    pub(in crate::scalar) fn region(&self, ordinal: usize) -> Option<&PreparedProofRegion> {
        // Eager overloads share the declaration's immutable table, not each other's terms.
        let local = ordinal.checked_sub(self.binding.region_base)?;
        self.binding.terms.get(local)?;
        self.regions.get(ordinal)?.as_ref()
    }
}

#[derive(Eq, Hash, PartialEq)]
enum Key {
    Instance(usize, SemanticInstanceId),
    Eager(usize, SemanticInstanceId),
    ParametricTemplate(usize, SemanticTemplateId),
}
type Materialization = Result<Arc<PreparedProofInstance>, PreparedProofInstantiationError>;
type ProofInstanceSlot = Arc<OnceLock<Materialization>>;

pub(in crate::scalar) struct ProofInstantiations {
    declarations: ScalarDeclarationEnvironment,
    overloads: ScalarOverloadEnvironment,
    entries: Mutex<HashMap<Key, ProofInstanceSlot>>,
    namespace: OnceLock<typing::ProofNamespace>,
    attachments: OnceLock<BTreeMap<SemanticModuleId, BTreeMap<String, Arc<[usize]>>>>,
}

impl ProofInstantiations {
    pub(in crate::scalar) fn new(
        declarations: ScalarDeclarationEnvironment, overloads: ScalarOverloadEnvironment,
    ) -> Self {
        Self { declarations, overloads, entries: Mutex::new(HashMap::new()), namespace: OnceLock::new(), attachments: OnceLock::new() }
    }

    pub(in crate::scalar) fn invalidate_snapshot(&mut self) {
        self.entries.get_mut().expect("proof instance registry").clear();
        self.namespace.take();
        self.attachments.take();
    }

    pub(in crate::scalar) fn attachments(
        &self, prepared: &PreparedScalarProject, module: &SemanticModuleId, name: &str,
    ) -> Option<Arc<[usize]>> {
        self.attachments.get_or_init(|| {
            let mut modules = BTreeMap::<_, BTreeMap<_, Vec<_>>>::new();
            for index in 0..prepared.proof_declarations().len() {
                let Some(selector) = prepared.proof_binding_selector(index) else { continue; };
                modules.entry(SemanticModuleId::from(&selector.module)).or_default()
                    .entry(selector.member.clone()).or_default().push(index);
            }
            modules.into_iter().map(|(module, members)| (module, members.into_iter()
                .map(|(member, declarations)| (member, Arc::from(declarations))).collect())).collect()
        }).get(module)?.get(name).cloned()
    }

    pub(in crate::scalar) fn get(&self, ordinal: usize, instance: &SemanticInstanceId) -> Option<Arc<PreparedProofInstance>> {
        self.entries.lock().expect("proof instance registry").get(&Key::Instance(ordinal, instance.clone()))
            .and_then(|entry| entry.get()?.as_ref().ok().cloned())
    }

    pub(in crate::scalar) fn materialize(
        &self, prepared: &PreparedScalarProject, ordinal: usize, instance: &SemanticInstanceId,
    ) -> Materialization {
        use PreparedProofInstantiationError as Error;
        let proof = prepared.proof_declarations().get(ordinal).ok_or(Error::WrongTarget)?;
        let selector = prepared.proof_binding_selector(ordinal).ok_or(Error::WrongTarget)?;
        if selector.external.is_some() || SemanticModuleId::from(&selector.module) != instance.template.function.module
            || selector.member != instance.template.function.name
        { return Err(Error::WrongTarget); }
        if prepared.proof_plans(ordinal).iter().any(|plan| plan.instance.as_ref() == Some(instance)) {
            return Err(Error::AlreadyPrepared);
        }
        if selector.incompatible_instances.contains(instance) { return Err(Error::IncompatibleHeader); }
        let key = Key::Instance(ordinal, instance.clone());
        if let Some(loaded) = self.entries.lock().expect("proof instance registry").get(&key)
            .and_then(|slot| slot.get()).cloned()
        {
            return loaded;
        }
        let project = prepared.project();
        let symbols = prepared.semantic_modules();
        let family = symbols.indexed_function(project, &instance.template.function).ok_or(Error::WrongTarget)?;
        let candidates = if family.overload_arms.is_empty() { std::slice::from_ref(family) } else { &family.overload_arms };
        let mut selected = candidates.iter().filter(|arm| symbols.template_id(
            project, &instance.template.function, arm,
        ).as_ref() == Some(&instance.template));
        let arm = selected.next().ok_or(Error::WrongTarget)?;
        if selected.next().is_some() { return Err(Error::Unavailable); }
        if instance.template.instance(instance.type_arguments.clone()).as_ref() != Some(instance) {
            return Err(Error::WrongTarget);
        }
        // Typecheck only one instance per exact typed key, even when
        // separate Check contexts demand it concurrently. Distinct keys
        // never hold the registry lock while preparing a proof body.
        let slot = self.entries.lock().expect("proof instance registry").entry(key).or_default().clone();
        slot.get_or_init(|| {
            let arguments = instance.type_arguments.iter().map(|ty|
                scalar_type(symbols, project, ty, proof.target.span)
            ).collect::<Option<Vec<_>>>().ok_or(Error::Unavailable)?;
            let substitution = arm.generic_parameters.iter().zip(arguments)
                .map(|(binder, argument)| (binder.name.clone(), argument)).collect();
            let ScalarType::Callable { parameters, outputs } = substitute_type(&arm.signature, &substitution)
                else { return Err(Error::Unavailable); };
            let mut binding = header_plan(proof, &selector.module, &selector.external, parameters, &outputs, Some(instance.clone()))
                .ok_or(Error::IncompatibleHeader)?;
            let namespace = self.namespace.get_or_init(|| typing::prepared_namespace(prepared));
            let (diagnostics, seeds) = typing::check_instance(
                prepared, ordinal, &mut binding, &self.declarations, &self.overloads, namespace, &[], Some(&substitution),
            );
            if !diagnostics.is_empty() { return Err(Error::Diagnostics(diagnostics)); }
            let regions = reference::resolve_instantiated_proof_regions(&project.modules, proof, seeds, &[])
                .map_err(Error::Diagnostics)?;
            Ok(Arc::new(PreparedProofInstance {
                module: (&proof.source).into(), proof: proof.name.clone(), source: proof.source.clone(),
                snapshot: Arc::clone(prepared.live_snapshot_token()), binding,
                typing_subject: ProofTypingSubject::Instance, regions: regions.into(),
            }))
        }).clone()
    }

    pub(in crate::scalar) fn get_parametric(&self, ordinal: usize, template: &SemanticTemplateId)
        -> Option<Arc<PreparedProofInstance>>
    {
        self.entries.lock().expect("proof instance registry")
            .get(&Key::ParametricTemplate(ordinal, template.clone()))
            .and_then(|entry| entry.get()?.as_ref().ok().cloned())
    }

    pub(in crate::scalar) fn retain_eager(&self, prepared: &PreparedScalarProject, ordinal: usize,
        instance: &SemanticInstanceId, regions: &super::region::ProofRegionTable) -> Materialization {
        use PreparedProofInstantiationError as Error;
        let proof = prepared.proof_declarations().get(ordinal).ok_or(Error::WrongTarget)?;
        let key = Key::Eager(ordinal, instance.clone());
        let slot = self.entries.lock().expect("proof instance registry").entry(key).or_default().clone();
        slot.get_or_init(|| {
            let mut plans = prepared.proof_plans(ordinal).iter().filter(|p| p.instance.as_ref() == Some(instance));
            let binding = plans.next().ok_or(Error::WrongTarget)?;
            if plans.next().is_some() || binding.plan.is_none() { return Err(Error::Unavailable); }
            Ok(Arc::new(PreparedProofInstance {
                module: (&proof.source).into(), proof: proof.name.clone(), source: proof.source.clone(),
                snapshot: Arc::clone(prepared.live_snapshot_token()), binding: binding.clone(),
                typing_subject: ProofTypingSubject::EagerInstance, regions: regions.clone(),
            }))
        }).clone()
    }

    pub(in crate::scalar) fn materialize_parametric(
        &self, prepared: &PreparedScalarProject, ordinal: usize, template: &SemanticTemplateId,
    ) -> Materialization {
        use PreparedProofInstantiationError as Error;
        let proof = prepared.proof_declarations().get(ordinal).ok_or(Error::WrongTarget)?;
        let selector = prepared.proof_binding_selector(ordinal).ok_or(Error::WrongTarget)?;
        if template.generic_arity == 0 || selector.external.is_some()
            || SemanticModuleId::from(&selector.module) != template.function.module
            || selector.member != template.function.name
        { return Err(Error::WrongTarget); }
        let project = prepared.project();
        let symbols = prepared.semantic_modules();
        let family = symbols.indexed_function(project, &template.function).ok_or(Error::WrongTarget)?;
        let candidates = if family.overload_arms.is_empty() { std::slice::from_ref(family) } else { &family.overload_arms };
        let mut selected = candidates.iter().filter(|arm|
            symbols.template_id(project, &template.function, arm).as_ref() == Some(template));
        let arm = selected.next().ok_or(Error::WrongTarget)?;
        if selected.next().is_some() { return Err(Error::Unavailable); }
        let key = Key::ParametricTemplate(ordinal, template.clone());
        let slot = self.entries.lock().expect("proof instance registry").entry(key).or_default().clone();
        slot.get_or_init(|| {
            let ScalarType::Callable { parameters, outputs } = &arm.signature
                else { return Err(Error::Unavailable); };
            // The original binder declarations remain in scope. No concrete
            // substitute, type enumeration, or inherited proof result.
            let mut binding = header_plan(proof, &selector.module, &selector.external, parameters.clone(), outputs, None)
                .ok_or(Error::IncompatibleHeader)?;
            let namespace = self.namespace.get_or_init(|| typing::prepared_namespace(prepared));
            let (diagnostics, seeds) = typing::check_instance(
                prepared, ordinal, &mut binding, &self.declarations, &self.overloads, namespace, &arm.generic_parameters, None,
            );
            if !diagnostics.is_empty() { return Err(Error::Diagnostics(diagnostics)); }
            let regions = reference::resolve_instantiated_proof_regions(
                &project.modules, proof, seeds, &arm.generic_parameters,
            ).map_err(Error::Diagnostics)?;
            Ok(Arc::new(PreparedProofInstance {
                module: (&proof.source).into(), proof: proof.name.clone(), source: proof.source.clone(),
                snapshot: Arc::clone(prepared.live_snapshot_token()), binding,
                typing_subject: ProofTypingSubject::ParametricTemplate(template.clone()), regions: regions.into(),
            }))
        }).clone()
    }
}

/// The same prepared declaration/type inference supplies candidate
/// identities for a logical citation; only an observed evaluation can
/// authorize their proof. A storage binding has no hypothetical target.
pub(in crate::scalar) fn logical_candidates(
    prepared: &PreparedScalarProject, ordinal: usize, actual: &[SemanticType],
) -> SemanticLookup<Vec<SemanticInstanceId>> {
    let Some(proof) = prepared.proof_declarations().get(ordinal) else { return SemanticLookup::Absent; };
    let Some(selector) = prepared.proof_binding_selector(ordinal) else { return SemanticLookup::Absent; };
    if selector.external.is_some() { return SemanticLookup::Absent; }
    let id = SemanticBodyId { module: (&selector.module).into(), name: selector.member.clone() };
    let project = prepared.project();
    let symbols = prepared.semantic_modules();
    let Some(family) = symbols.indexed_function(project, &id) else { return SemanticLookup::Absent; };
    let Some(actual_scalars) = actual.iter().map(|ty| scalar_type(symbols, project, ty, proof.target.span))
        .collect::<Option<Vec<_>>>() else { return SemanticLookup::Unavailable; };
    let arms = if family.overload_arms.is_empty() { std::slice::from_ref(family) } else { &family.overload_arms };
    let mut candidates = Vec::new();
    for arm in arms {
        let ScalarType::Callable { parameters, .. } = &arm.signature else { return SemanticLookup::Unavailable; };
        if parameters.len() != actual.len() { continue; }
        let mut bindings = BTreeMap::new();
        if !parameters.iter().zip(&actual_scalars).all(|(expected, input)|
            infer_overload_substitutions(expected, input, &arm.generic_parameters, &mut bindings))
        {
            continue;
        }
        // An output-only binder can affect which candidate was intended.
        // Do not pick a different arm just because this one needs evidence.
        let Some(arguments) = arm.generic_parameters.iter().map(|parameter|
            symbols.resolve_bound_type(project, bindings.get(&parameter.name)?, &[]))
            .collect::<Option<Vec<_>>>() else { return SemanticLookup::Unavailable; };
        let Some(template) = symbols.template_id(project, &id, arm) else { return SemanticLookup::Unavailable; };
        let Some(instance) = template.instance(arguments) else { return SemanticLookup::Unavailable; };
        let substituted = substitute_type(&arm.signature, &bindings);
        let Some(SemanticType::Callable { parameters, .. }) = symbols.resolve_bound_type(project, &substituted, &[])
            else { return SemanticLookup::Unavailable; };
        if parameters.as_slice() == actual { candidates.push(instance); }
    }
    SemanticLookup::Found(candidates)
}

/// Canonical typed candidate recipes for a logical proof citation. This
/// selects no value and executes no code. An output-only binder can
/// still make the family ambiguous, so it is never silently skipped.
pub(in crate::scalar) fn logical_template_candidates(
    prepared: &PreparedScalarProject, ordinal: usize, actual: &[SemanticType],
) -> SemanticLookup<Vec<(SemanticTemplateId, Vec<SemanticType>)>> {
    use super::super::semantic::SemanticArgumentInference;
    let Some(selector) = prepared.proof_binding_selector(ordinal) else { return SemanticLookup::Absent; };
    if selector.external.is_some() { return SemanticLookup::Absent; }
    let id = SemanticBodyId { module: (&selector.module).into(), name: selector.member.clone() };
    let templates = match prepared.semantic_templates(&id).result {
        SemanticLookup::Found(rows) => rows,
        SemanticLookup::Absent => return SemanticLookup::Absent,
        SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
    };
    let mut found = Vec::new();
    for row in templates {
        match row.id.infer_arguments_from_inputs(actual) {
            SemanticArgumentInference::Exact(arguments) => found.push((row.id, arguments)),
            SemanticArgumentInference::Underdetermined => return SemanticLookup::Unavailable,
            SemanticArgumentInference::NoMatch => {},
        }
    }
    SemanticLookup::Found(found)
}

fn scalar_type(
    symbols: &SemanticModuleIndex, project: &ScalarProject, ty: &SemanticType, span: ByteSpan,
) -> Option<ScalarType> {
    use SemanticPrimitive as P;
    use SemanticType as S;
    use ScalarType as T;
    let lower = |ty: &SemanticType| scalar_type(symbols, project, ty, span);
    Some(match ty {
        S::Primitive(primitive) => match primitive {
            P::Unit => T::Unit, P::Bool => T::Bool, P::Char => T::Char, P::ArtifactId => T::ArtifactId,
            P::StorageRegion => T::StorageRegion,
            P::I8 => T::I8, P::I16 => T::I16, P::I32 => T::I32, P::I64 => T::I64, P::I128 => T::I128,
            P::U8 => T::U8, P::U16 => T::U16, P::U32 => T::U32, P::U64 => T::U64, P::U128 => T::U128,
            P::F32 => T::F32, P::F64 => T::F64,
        },
        S::RawPointer(inner) => T::RawPointer(Box::new(lower(inner)?)),
        S::CheckedReference { mutability, inner } => T::CheckedReference {
            mutability: *mutability, inner: Box::new(lower(inner)?),
        },
        S::Callable { outputs, parameters } => T::Callable {
            outputs: ScalarOutputSequence { span, outputs: outputs.iter().map(|ty|
                Some(ScalarOutput { span, ty: lower(ty)? })
            ).collect::<Option<_>>()? },
            parameters: parameters.iter().map(lower).collect::<Option<_>>()?,
        },
        S::Struct { module, name } => {
            let SemanticLookup::Found(owner) = symbols.module(project, module) else { return None; };
            let mut candidates = owner.structs.iter().filter(|declaration| &declaration.name == name);
            let id = candidates.next()?.id.clone();
            if candidates.next().is_some() { return None; }
            T::Struct(id)
        }
        S::Enum { module, name } => {
            let SemanticLookup::Found(owner) = symbols.module(project, module) else { return None; };
            let mut candidates = owner.enums.iter().filter(|declaration| &declaration.name == name);
            let id = candidates.next()?.id.clone();
            if candidates.next().is_some() { return None; }
            T::Enum(id)
        }
        S::Array { element, length } => T::Array { element: Box::new(lower(element)?), length: *length, length_span: span, span },
        S::RuntimeArray { element } => T::RuntimeArray { element: Box::new(lower(element)?), span },
        S::TypeParameter(_) => return None,
    })
}
