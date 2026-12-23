//! Observes real execution facts through Semantic Prepare rather than
//! reconstructing evaluation order, reading source, or running Build.

use super::super::semantic::AnalysisContainer;

use super::super::{
    PreparedScalarProject, ScalarLayout, SemanticCaptureFact, SemanticAssignment, SemanticBindingInstall, SemanticBodyId, SemanticClosureSite, SemanticLexicalRoot, SemanticConstant, SemanticDefinition, SemanticExecutionAddress, SemanticFact,
    SemanticFlow, SemanticInvocation, SemanticLocalSlot, SemanticLookup, SemanticModuleId, SemanticNode, SemanticNominalId, SemanticOperand,
    SemanticOperation, SemanticProjection, SemanticQuery, SemanticQuerySession,
    SemanticPublishedOutput, SemanticReads, SemanticStorageFact, SemanticTemplateId, SemanticType,
};

/// An occurrence's own operation and its typed value. Other facts (operands,
/// invocation, storage, projections) are queried separately as they are used.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedOperation {
    pub operation: SemanticOperation,
    pub ty: SemanticType,
    pub constant: Option<SemanticConstant>,
}

use std::collections::HashMap;
use std::sync::Arc;

pub struct PreparedExecution<'p> {
    reads: SemanticQuerySession<'p>,
    pub(super) graphs: HashMap<SemanticExecutionAddress, Arc<super::ExecutionGraph>>,
    pub(super) prepared: &'p PreparedScalarProject,
    pub(super) requires_checked_access_policy: bool,
    qualified_array_field_values: HashMap<SemanticExecutionAddress, Arc<[usize]>>,
    checked_access_expression_leaves: HashMap<SemanticExecutionAddress, Arc<[usize]>>,
}

fn module_of(root: &SemanticExecutionAddress) -> Option<&SemanticModuleId> {
    use SemanticExecutionAddress as Root;
    match root {
        Root::Callable(template) => Some(&template.function.module),
        Root::ModuleInitialization(module) => Some(module),
        Root::Closure { root: SemanticLexicalRoot::Callable(template), .. } => Some(&template.function.module),
        Root::Closure { root: SemanticLexicalRoot::ModuleInitialization(module), .. } => Some(module),
        _ => None,
    }
}

impl<'p> PreparedExecution<'p> {
    pub fn new(project: &'p PreparedScalarProject) -> Self {
        Self { reads: project.semantic_queries(), graphs: HashMap::new(), prepared: project,
            requires_checked_access_policy: false, qualified_array_field_values: HashMap::new(), checked_access_expression_leaves: HashMap::new() }
    }

    /// Opt in only in the Check driver and its proof subregions. Runtime
    /// observations use the ordinary Prepare without the Check-only lens.
    pub(crate) fn use_check_policy_scope(&mut self) {
        if self.reads.begin_check() {
            self.graphs.clear();
            self.checked_access_expression_leaves.clear();
            self.qualified_array_field_values.clear();
            let _previous = self.reads.drain();
        }
    }

    pub(super) fn is_check_policy_scope(&self) -> bool { self.reads.is_check_only() }

    pub(super) fn proof_attachment_facts(&mut self, member: &SemanticBodyId)
        -> SemanticLookup<Vec<crate::scalar::proof::SemanticProofAttachment>>
    {
        only(self.reads.read(SemanticQuery::ProofAttachments {
            module: member.module.clone(), member: member.name.clone(),
        }), |fact| match fact { SemanticFact::ProofAttachments(rows) => Some(rows), _ => None })
    }

    pub(crate) fn take_reads(&mut self) -> super::super::SemanticReads {
        // The next receipt session must observe its own Flow dependencies.
        self.graphs.clear();
        self.checked_access_expression_leaves.clear();
        self.qualified_array_field_values.clear();
        self.reads.drain()
    }

    pub(super) fn allocator_protocol(&mut self, id: &SemanticNominalId)
        -> SemanticLookup<super::super::SemanticAllocatorProtocol>
    {
        only(self.reads.read(SemanticQuery::AllocatorProtocol(id.clone())), |fact| match fact {
            SemanticFact::AllocatorProtocol(protocol) => Some(protocol), _ => None,
        })
    }

    pub(super) fn generator_materialization(
        &mut self, root: &SemanticExecutionAddress, ordinal: usize,
    ) -> SemanticLookup<(usize, usize, SemanticBindingInstall)> {
        match self.reads.read(SemanticQuery::GeneratorMaterialization { root: root.clone(), ordinal }) {
            SemanticLookup::Found(SemanticFact::GeneratorMaterialization { block, item }) =>
                self.binding_install(root, block, item).map(|binding| (block, item, binding)),
            SemanticLookup::Absent => SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
            _ => SemanticLookup::Unavailable,
        }
    }

    pub(super) fn target_layout(&mut self, root: &SemanticExecutionAddress)
        -> SemanticLookup<crate::ScalarTargetLayout>
    {
        let Some(module) = module_of(root) else { return SemanticLookup::Unavailable; };
        only(self.reads.read(SemanticQuery::TargetLayout(module.clone())), |fact| match fact {
            SemanticFact::TargetLayout(layout) => Some(layout), _ => None,
        })
    }

    pub(super) fn type_layout(&mut self, root: &SemanticExecutionAddress, ty: &SemanticType)
        -> SemanticLookup<ScalarLayout>
    {
        let Some(module) = module_of(root) else { return SemanticLookup::Unavailable; };
        only(self.reads.read(SemanticQuery::TypeLayout { module: module.clone(), ty: ty.clone() }), |fact| match fact {
            SemanticFact::TypeLayout(layout) => Some(layout), _ => None,
        })
    }

    pub fn flow(&mut self, root: &SemanticExecutionAddress) -> SemanticLookup<SemanticFlow> {
        only(self.reads.read(SemanticQuery::Flow(root.clone())), |fact| match fact {
            SemanticFact::Flow(flow) => Some(flow), _ => None,
        })
    }

    pub fn operation(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<ObservedOperation>
    {
        only(self.reads.read(SemanticQuery::Operation { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::Operation { operation, ty, constant } => Some(ObservedOperation { operation, ty, constant }),
            _ => None,
        })
    }

    pub(super) fn qualified_array_field(
        &mut self, root: &SemanticExecutionAddress, value: usize, type_arguments: &[SemanticType],
    ) -> SemanticLookup<crate::SemanticQualifiedArrayField> {
        only(self.reads.read(SemanticQuery::QualifiedArrayField { root: root.clone(), value, type_arguments: type_arguments.to_vec() }),
            |fact| match fact { SemanticFact::QualifiedArrayField(field) => Some(field), _ => None })
    }

    pub(super) fn is_qualified_array_field_value(&mut self, root: &SemanticExecutionAddress, ordinal: usize) -> Option<bool> {
        if let Some(values) = self.qualified_array_field_values.get(root) {
            return Some(values.binary_search(&ordinal).is_ok());
        }
        let SemanticLookup::Found(SemanticFact::QualifiedArrayFieldValues(values)) =
            self.reads.read(SemanticQuery::QualifiedArrayFieldValues(root.clone())) else { return None; };
        let result = values.binary_search(&ordinal).is_ok();
        self.qualified_array_field_values.insert(root.clone(), values.into());
        Some(result)
    }

    pub(super) fn is_checked_access_expression_leave(&mut self, root: &SemanticExecutionAddress, ordinal: usize) -> Option<bool> {
        if let Some(indices) = self.checked_access_expression_leaves.get(root) {
            return Some(indices.binary_search(&ordinal).is_ok());
        }
        let SemanticLookup::Found(SemanticFact::CheckedAccessExpressionLeaves(indices)) =
            self.reads.read(SemanticQuery::CheckedAccessExpressionLeaves(root.clone())) else { return None; };
        let selected = indices.binary_search(&ordinal).is_ok();
        self.checked_access_expression_leaves.insert(root.clone(), indices.into());
        Some(selected)
    }

    pub(super) fn checked_access_site(&mut self, root: &SemanticExecutionAddress, occurrence: usize,
        type_arguments: &[SemanticType]) -> SemanticLookup<super::super::SemanticCheckedAccessSite>
    {
        only(self.reads.read(SemanticQuery::CheckedAccessSite {
            root: root.clone(), occurrence, type_arguments: type_arguments.to_vec(),
        }), |fact| match fact {
            SemanticFact::CheckedAccessSite(site) => Some(site), _ => None,
        })
    }

    pub(super) fn effective_checked_access_policy(&mut self)
        -> SemanticLookup<super::super::SemanticCheckedAccessPolicy>
    {
        only(self.reads.read(SemanticQuery::EffectiveCheckedAccessPolicy), |fact| match fact {
            SemanticFact::EffectiveCheckedAccessPolicy(policy) => Some(policy), _ => None,
        })
    }

    pub(super) fn selected_integer_mode(
        &mut self, root: &SemanticExecutionAddress, ordinal: usize, type_arguments: &[SemanticType],
    ) -> SemanticLookup<super::super::SemanticInstanceId> {
        only(self.reads.read(SemanticQuery::SelectedIntegerMode {
            root: root.clone(), ordinal, type_arguments: type_arguments.to_vec(),
        }), |fact| match fact {
            SemanticFact::SelectedIntegerMode(binding) => Some(binding), _ => None,
        })
    }

    pub(super) fn selected_compound_integer_mode(
        &mut self, root: &SemanticExecutionAddress, site: super::super::SemanticAssignmentSite,
        lane: usize, type_arguments: &[SemanticType],
    ) -> SemanticLookup<super::super::SemanticInstanceId> {
        only(self.reads.read(SemanticQuery::SelectedCompoundIntegerMode {
            root: root.clone(), site, lane, type_arguments: type_arguments.to_vec(),
        }), |fact| match fact {
            SemanticFact::SelectedIntegerMode(binding) => Some(binding), _ => None,
        })
    }

    pub fn operands(&mut self, root: &SemanticExecutionAddress, parent: SemanticNode)
        -> SemanticLookup<Vec<SemanticOperand>>
    {
        only(self.reads.read(SemanticQuery::Operands { root: root.clone(), parent }), |fact| match fact {
            SemanticFact::Operands(operands) => Some(operands), _ => None,
        })
    }

    pub fn invocation(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<SemanticInvocation>
    {
        only(self.reads.read(SemanticQuery::Invocation { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::Invocation(invocation) => Some(invocation), _ => None,
        })
    }

    pub(super) fn capture(&mut self, root: &SemanticExecutionAddress, slot: usize)
        -> SemanticLookup<SemanticCaptureFact>
    {
        only(self.reads.read(SemanticQuery::Capture { root: root.clone(), slot }), |fact| match fact {
            SemanticFact::Capture(capture) => Some(capture), _ => None,
        })
    }

    pub(super) fn local_closure_binding(&mut self, root: &SemanticExecutionAddress, block: usize, item: usize)
        -> SemanticLookup<(SemanticLocalSlot, SemanticType)>
    {
        only(self.reads.read(SemanticQuery::LocalClosureBinding { root: root.clone(), block, item }), |fact| match fact {
            SemanticFact::LocalClosureBinding { slot, signature } => Some((slot, signature)), _ => None,
        })
    }

    pub fn storage(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<SemanticStorageFact>
    {
        only(self.reads.read(SemanticQuery::Storage { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::Storage(storage) => Some(storage), _ => None,
        })
    }

    pub fn projection(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<SemanticProjection>
    {
        only(self.reads.read(SemanticQuery::Projection { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::Projection(projection) => Some(projection), _ => None,
        })
    }

    pub fn value_projection(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<SemanticProjection>
    {
        only(self.reads.read(SemanticQuery::ValueProjection { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::Projection(projection) => Some(projection), _ => None,
        })
    }

    pub(super) fn analysis_container(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<AnalysisContainer>
    {
        only(self.reads.read(SemanticQuery::AnalysisContainer { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::AnalysisContainer(container) => Some(container), _ => None,
        })
    }

    pub fn literal_field(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<SemanticProjection>
    {
        only(self.reads.read(SemanticQuery::LiteralField { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::Projection(field) => Some(field), _ => None,
        })
    }

    pub fn variant_constructor(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<SemanticProjection>
    {
        only(self.reads.read(SemanticQuery::VariantConstructor { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::Projection(variant) => Some(variant), _ => None,
        })
    }

    pub fn match_payload(&mut self, root: &SemanticExecutionAddress, block: usize)
        -> SemanticLookup<Vec<SemanticLocalSlot>>
    {
        only(self.reads.read(SemanticQuery::MatchPayload { root: root.clone(), block }), |fact| match fact {
            SemanticFact::MatchPayload(slots) => Some(slots), _ => None,
        })
    }

    pub fn binding_install(&mut self, root: &SemanticExecutionAddress, block: usize, item: usize)
        -> SemanticLookup<SemanticBindingInstall>
    {
        only(self.reads.read(SemanticQuery::BindingInstall { root: root.clone(), block, item }), |fact| match fact {
            SemanticFact::BindingInstall(binding) => Some(binding), _ => None,
        })
    }

    pub(super) fn expression_assignment(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<crate::SemanticExpressionAssignment>
    {
        only(self.reads.read(SemanticQuery::ExpressionAssignment { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::ExpressionAssignment(assignment) => Some(assignment), _ => None,
        })
    }

    pub fn assignment_group(&mut self, root: &SemanticExecutionAddress, block: usize, item: usize)
        -> SemanticLookup<SemanticAssignment>
    {
        only(self.reads.read(SemanticQuery::AssignmentGroup { root: root.clone(), block, item }), |fact| match fact {
            SemanticFact::AssignmentGroup(assignment) => Some(assignment), _ => None,
        })
    }

    pub fn published_outputs(&mut self, root: &SemanticExecutionAddress, block: usize)
        -> SemanticLookup<Vec<SemanticPublishedOutput>>
    {
        only(self.reads.read(SemanticQuery::PublishedOutputs { root: root.clone(), block }), |fact| match fact {
            SemanticFact::PublishedOutputs(outputs) => Some(outputs), _ => None,
        })
    }

    pub fn location(&mut self, root: &SemanticExecutionAddress, ordinal: usize)
        -> SemanticLookup<wosy_syntax::SourceSpan>
    {
        only(self.reads.read(SemanticQuery::OccurrenceLocation { root: root.clone(), ordinal }), |fact| match fact {
            SemanticFact::OccurrenceLocation(span) => Some(span), _ => None,
        })
    }

    pub fn initialization_dispatch(&mut self, module: &SemanticModuleId, item: usize)
        -> SemanticLookup<Option<SemanticModuleId>>
    {
        only(self.reads.read(SemanticQuery::InitializationDispatch { module: module.clone(), item }), |fact| match fact {
            SemanticFact::InitializationDispatch(target) => Some(target), _ => None,
        })
    }

    pub(super) fn raw_field_offset(
        &mut self, root: &SemanticExecutionAddress, owner: &SemanticNominalId, name: &str,
    ) -> Option<u64> {
        let SemanticLookup::Found(selected_target) = self.target_layout(root) else { return None; };
        let SemanticLookup::Found(SemanticDefinition::Struct { fields, bit_backing: None, .. }) =
            self.nominal_definition(owner) else { return None; };
        let index = fields.iter().position(|field| field.name == name && field.bits.is_none())?;
        let SemanticLookup::Found(crate::SemanticLayout::Struct { fields, target, .. }) =
            self.nominal_layout(owner) else { return None; };
        if target != selected_target { return None; }
        fields.get(index)?.0
    }

    pub(super) fn nominal_layout(&mut self, id: &SemanticNominalId) -> SemanticLookup<crate::SemanticLayout> {
        only(self.reads.read(SemanticQuery::NominalLayout(id.clone())), |fact| match fact {
            SemanticFact::Layout(layout) => Some(layout), _ => None,
        })
    }

    /// Check the ordinary selected std definition used to construct a
    /// literal, not a replacement type inferred from a field spelling.
    pub(crate) fn is_utf8_literal_layout(&mut self, owner: &SemanticNominalId) -> bool {
        use super::super::{SemanticNominalKind, SemanticPrimitive};
        if owner.kind != SemanticNominalKind::Struct || owner.module.package != "std" || owner.name != "utf8" {
            return false;
        }
        let SemanticLookup::Found(SemanticDefinition::Struct { fields, bit_backing: None, .. }) =
            self.nominal_definition(owner) else { return false; };
        let [data, length] = fields.as_slice() else { return false; };
        let byte_pointer = matches!(&data.ty, SemanticType::RawPointer(inner)
            if **inner == SemanticType::Primitive(SemanticPrimitive::U8));
        data.name == "data" && data.bits.is_none() && byte_pointer
            && length.name == "length" && length.bits.is_none()
            && length.ty == SemanticType::Primitive(SemanticPrimitive::U64)
    }

    pub(super) fn nominal_definition(&mut self, id: &SemanticNominalId) -> SemanticLookup<SemanticDefinition> {
        only(self.reads.read(SemanticQuery::NominalDefinition(id.clone())), |fact| match fact {
            SemanticFact::Definition(definition) => Some(definition), _ => None,
        })
    }

    pub(super) fn package_callable_bindings(&mut self, scope: &SemanticModuleId)
        -> SemanticLookup<Vec<(crate::SemanticSymbolId, SemanticType)>>
    {
        only(self.reads.read(SemanticQuery::PackageCallableBindings {
            project: scope.project.clone(), package: scope.package.clone(),
        }), |fact| match fact { SemanticFact::PackageCallableBindings(bindings) => Some(bindings), _ => None })
    }

    pub(super) fn package_callables(&mut self, scope: &SemanticModuleId)
        -> SemanticLookup<Vec<SemanticBodyId>>
    {
        only(self.reads.read(SemanticQuery::PackageCallables {
            project: scope.project.clone(), package: scope.package.clone(),
        }), |fact| match fact { SemanticFact::PackageCallables(callables) => Some(callables), _ => None })
    }

    pub(super) fn callable_templates(&mut self, body: SemanticBodyId)
        -> SemanticLookup<Vec<SemanticTemplateId>>
    {
        only(self.reads.read(SemanticQuery::CallableTemplates(body)), |fact| match fact {
            SemanticFact::CallableTemplates(templates) => Some(templates), _ => None,
        })
    }

    pub fn finish(self) -> SemanticReads { self.reads.finish() }
}

fn only<T>(lookup: SemanticLookup<SemanticFact>, map: impl FnOnce(SemanticFact) -> Option<T>)
    -> SemanticLookup<T>
{
    match lookup {
        SemanticLookup::Found(fact) => map(fact).map_or(SemanticLookup::Unavailable, SemanticLookup::Found),
        SemanticLookup::Absent => SemanticLookup::Absent,
        SemanticLookup::Unavailable => SemanticLookup::Unavailable,
        SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BinaryOperator, ScalarPreparationInputs, ScalarTargetLayout, SemanticBodyId,
        SemanticFlowGuard, SemanticModuleId, SemanticStorageFact, SemanticLocalSlot,
        derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project,
    };
    use wosy_syntax::SourceIdentity;

    #[test]
    fn reads_typed_flow_conditions_and_operands_without_build() {
        let source = SourceIdentity::new("project".into(), "p".into(), "main.w".into(), "r1".into());
        let module = SemanticModuleId::from(&source);
        let text = "%%start\nbool(u8,u8) f = fn(a,b) { a < b };\n%%end";
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics));
        let ordinary = prepared.semantic_ordinary_body(&SemanticBodyId { module, name: "f".into() });
        let SemanticLookup::Found(body) = ordinary.result else { panic!("missing f"); };
        let root = body.template_id().unwrap().clone().into();
        let compare = body.occurrences().find(|row| row.operation == SemanticOperation::Binary(BinaryOperator::Less)).unwrap();
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("missing flow"); };
        assert!(flow.edges.iter().any(|edge| edge.guard == SemanticFlowGuard::Next));
        let SemanticLookup::Found(observed) = engine.operation(&root, compare.ordinal) else { panic!("missing operation"); };
        assert_eq!(observed.operation, compare.operation);
        let SemanticLookup::Found(operands) = engine.operands(&root, SemanticNode::Expression(compare.ordinal)) else { panic!("missing operands"); };
        assert_eq!(operands.len(), 2);
        for (expected, operand) in operands.into_iter().enumerate() {
            let SemanticNode::Expression(ordinal) = operand.child else { panic!("expected expression"); };
            assert_eq!(engine.storage(&root, ordinal), SemanticLookup::Found(SemanticStorageFact::Local(
                SemanticLocalSlot::Parameter { position: expected }
            )));
        }
        assert_eq!(engine.finish().reads().count(), 5);
    }
}

pub(super) fn closure_address(owner: &SemanticExecutionAddress, site: SemanticClosureSite)
    -> Option<SemanticExecutionAddress>
{
    use SemanticExecutionAddress as Root;
    let (root, mut path) = match owner {
        Root::Callable(template) => (SemanticLexicalRoot::Callable(template.clone()), vec![]),
        Root::ModuleInitialization(module) => (SemanticLexicalRoot::ModuleInitialization(module.clone()), vec![]),
        Root::Closure { root, path } => (root.clone(), path.clone()),
        #[allow(unreachable_patterns)]
        _ => return None,
    };
    path.push(site);
    Some(Root::Closure { root, path })
}
