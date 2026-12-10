//! The Prepare observations still belong to the shared template snapshot.
//! Concrete arguments are a separate derivation input, not a modification
//! of those receipts or an authorization to reuse across specializations.

use super::ownership_flow::LoweringError;
use super::ownership_prepare::{self, PlaceRoot, PlaceStep, PreparedAccesses, PreparedPlace, ValueSource};
use super::{
    CopyPolicy, ScalarReferenceMutability, SemanticDefinition, SemanticExecutionAddress, SemanticFact,
    SemanticInstanceId, SemanticInvocationTarget, SemanticLexicalRoot, SemanticNominalId, SemanticNominalKind,
    SemanticQuery, SemanticQuerySession, SemanticType,
};

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(super) struct Context {
    pub(super) scope: SemanticExecutionAddress,
    pub(super) instance: Option<SemanticInstanceId>,
}

impl Context {
    pub(super) fn validated(
        scope: &SemanticExecutionAddress,
        instance: Option<&SemanticInstanceId>,
    ) -> Result<Self, LoweringError> {
        let arity = match scope {
            SemanticExecutionAddress::Callable(template)
            | SemanticExecutionAddress::Closure { root: SemanticLexicalRoot::Callable(template), .. }
                => template.generic_arity,
            _ => 0,
        };
        if arity != 0 && instance.is_none() {
            return Err(LoweringError::UnsupportedReferenceTransport);
        }
        if let Some(instance) = instance {
            let same = match scope {
                SemanticExecutionAddress::Callable(template) => template == &instance.template,
                SemanticExecutionAddress::Closure { root: SemanticLexicalRoot::Callable(template), .. } =>
                    template == &instance.template,
                _ => false,
            };
            if !same || instance.template.instance(instance.type_arguments.clone()).as_ref() != Some(instance) {
                return Err(LoweringError::UnsupportedReferenceTransport);
            }
        }
        Ok(Self { scope: scope.clone(), instance: instance.cloned() })
    }

    pub(super) fn instantiate(&self, ty: &mut SemanticType) -> Result<(), LoweringError> {
        let Some(instance) = &self.instance else { return Ok(()); };
        fn apply(ty: &mut SemanticType, args: &[SemanticType]) -> Result<(), LoweringError> {
            match ty {
                SemanticType::TypeParameter(position) => {
                    *ty = args.get(*position).cloned().ok_or(LoweringError::UnsupportedReferenceTransport)?;
                }
                SemanticType::RawPointer(inner) | SemanticType::CheckedReference { inner, .. }
                | SemanticType::Array { element: inner, .. } | SemanticType::RuntimeArray { element: inner } =>
                    apply(inner, args)?,
                SemanticType::Callable { outputs, parameters } => {
                    for row in outputs.iter_mut().chain(parameters) {
                        apply(row, args)?;
                    }
                }
                _ => {}
            }
            Ok(())
        }
        apply(ty, &instance.type_arguments)
    }

    fn place(&self, place: &mut PreparedPlace) -> Result<(), LoweringError> {
        self.instantiate(&mut place.ty)?;
        match &mut place.root {
            PlaceRoot::CheckedReference { ty, .. } | PlaceRoot::RawPointer { ty, .. } => self.instantiate(ty)?,
            PlaceRoot::Captured(cell) => self.instantiate(&mut cell.ty)?,
            PlaceRoot::Storage(_) => {}
        }
        for part in &mut place.steps {
            if let PlaceStep::Index { ty, .. } = part {
                self.instantiate(ty)?;
            }
        }
        Ok(())
    }

    pub(super) fn accesses(
        &self,
        session: &mut SemanticQuerySession<'_>,
        access: &mut PreparedAccesses,
    ) -> Result<(), LoweringError> {
        if self.instance.is_none() {
            return Ok(());
        }
        for row in &mut access.value_sources {
            self.instantiate(&mut row.ty)?;
            if row.policy == CopyPolicy::Deferred {
                row.policy = concrete_policy(session, &row.ty)?;
            }
            match &mut row.source {
                ValueSource::Place(place) => self.place(place)?,
                ValueSource::Named(PlaceRoot::Captured(cell)) => self.instantiate(&mut cell.ty)?,
                _ => {}
            }
        }
        for row in &mut access.places {
            self.place(&mut row.place)?;
        }
        for place in access.block_assignments.iter_mut().flat_map(|row| &mut row.destinations)
            .chain(access.expression_assignments.iter_mut().flat_map(|row| &mut row.destinations))
        {
            self.place(place)?;
        }
        for (_, binding) in &mut access.bindings {
            for receiver in &mut binding.receivers {
                self.instantiate(&mut receiver.ty)?;
            }
        }
        for row in &mut access.closures {
            for cell in &mut row.cells {
                self.instantiate(&mut cell.ty)?;
            }
        }
        for row in &mut access.calls {
            let call = &mut row.call;
            for ty in call.signature.inputs.iter_mut().chain(&mut call.signature.outputs).chain(&mut call.type_arguments) {
                self.instantiate(ty)?;
            }
            if let SemanticInvocationTarget::Template { target, arguments } = &mut call.target {
                for ty in arguments.iter_mut() {
                    self.instantiate(ty)?;
                }
                let instance = target.instance(arguments.clone()).ok_or(LoweringError::UnsupportedReferenceTransport)?;
                call.target = SemanticInvocationTarget::Instance(instance);
            }
        }
        Ok(())
    }
}

// An instantiated policy reuses the exact resolved declaration's policy.
// Array/reference/callable rules are independent of the representation or
// layout assigned by a backend.
pub(super) fn concrete_policy(
    session: &mut SemanticQuerySession<'_>,
    ty: &SemanticType,
) -> Result<CopyPolicy, LoweringError> {
    let nominal = match ty {
        SemanticType::Primitive(_) | SemanticType::RawPointer(_) | SemanticType::Callable { .. }
        | SemanticType::CheckedReference { mutability: ScalarReferenceMutability::Shared, .. } =>
            return Ok(CopyPolicy::Copy),
        SemanticType::CheckedReference { mutability: ScalarReferenceMutability::Mutable, .. }
        | SemanticType::RuntimeArray { .. } => return Ok(CopyPolicy::Move),
        SemanticType::Array { element, .. } => return concrete_policy(session, element),
        SemanticType::Struct { module, name } =>
            SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Struct },
        SemanticType::Enum { module, name } =>
            SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Enum },
        SemanticType::TypeParameter(_) => return Err(LoweringError::UnsupportedReferenceTransport),
    };
    match ownership_prepare::read(session, SemanticQuery::NominalDefinition(nominal))? {
        SemanticFact::Definition(SemanticDefinition::Struct { policy: policy @ (CopyPolicy::Copy | CopyPolicy::Move), .. })
        | SemanticFact::Definition(SemanticDefinition::Enum { policy: policy @ (CopyPolicy::Copy | CopyPolicy::Move), .. }) =>
            Ok(policy),
        _ => Err(LoweringError::UnsupportedReferenceTransport),
    }
}
