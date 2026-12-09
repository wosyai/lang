use std::collections::BTreeSet;
use std::marker::PhantomData;

use super::super::reference::{
    BlockOrdinal, FunctionCallSites, OccurrenceEdge as Edge, OccurrenceNode as Node, OccurrenceParent as Parent,
    OccurrenceRole,
};
use super::super::reference::aggregate::ordinary_value;
use super::super::typecheck::expression_span;
use super::super::{
    CoreOperationId, ResolvedCallTarget, ScalarBindingOutput, ScalarBindingOutputOrigin, ScalarBlock,
    ScalarAssignment, ScalarBlockItem, ScalarBlockItemRole, ScalarExpression, ScalarPlace,
};
use super::*;

#[cfg(test)]
mod initializer_facts_tests;

pub(crate) struct InitializerCallNodes<'a> {
    source: &'a SourceIdentity,
    targets: HashMap<*const ScalarExpression, (usize, &'a ModuleInitializationCallTarget)>,
    members: HashMap<*const ScalarExpression, BoundInitializerMember<'a>>,
    enum_constructors: HashMap<*const ScalarExpression, &'a (crate::ScalarEnumId, u32)>,
    call_signatures: HashMap<*const ScalarExpression, &'a CheckedCallSignature>,
    names: HashMap<*const ScalarExpression, &'a InitializationName>,
    read_roots: HashMap<*const ScalarPlace, &'a InitializationStorage>,
    imported_places: HashMap<*const ScalarPlace, &'a SourceSpan>,
    generated_array_types: HashMap<*const ScalarExpression, &'a ScalarType>,
    float_types: HashMap<*const ScalarExpression, &'a ScalarType>,
    integer_mode_types: HashMap<*const ScalarExpression, &'a ScalarType>,
    value_projections: HashMap<*const ScalarExpression, (&'a ScalarStructFieldId, &'a ScalarType)>,
    branch_outputs: HashMap<*const ScalarExpression, &'a [ScalarType]>,
    integer_conversion_sources: HashMap<*const ScalarExpression, &'a ScalarType>,
    ordered_comparison_operands: HashMap<*const ScalarExpression, &'a ScalarType>,
    module_introductions: std::collections::HashSet<*const ScalarPlace>,
    module_allocator_roots: std::collections::HashSet<*const ScalarExpression>,
    lexical_constructions: Vec<AuthoredLexicalOccurrence<'a>>,
    checked_local_arrays: HashSet<*const ScalarBinding>,
    checked_local_indexes: HashMap<*const ScalarPlace, (*const ScalarPlace, ByteSpan)>,
    checked_immediate_element_addresses: HashMap<*const ScalarExpression, &'a ScalarType>,
    module_addresses: HashMap<*const ScalarExpression, &'a SourceSpan>,
    module_callable_values: HashMap<*const ScalarExpression, SourceSpan>,
    module_destinations: HashMap<*const ScalarPlace, SourceSpan>,
    items: PhantomData<&'a [ScalarItem]>,
}

impl InitializerCallNodes<'_> {
    pub(crate) fn source(&self) -> &SourceIdentity {
        self.source
    }
}

#[derive(Clone, Copy)]
pub(crate) struct BoundInitializerMember<'a> {
    pub(crate) identity: &'a InitializationMember,
    pub(crate) ty: &'a ScalarType,
}

#[derive(Default)]
struct InitializerLexicalSites {
    occurrences: HashMap<OccurrenceOrdinal, (Parent, Edge)>,
    blocks: HashMap<BlockOrdinal, (Parent, Edge)>,
}

impl InitializerLexicalSites {
    fn containing_item(&self, mut site: (Parent, Edge)) -> Option<BlockPosition> {
        loop {
            let (parent, edge) = site;
            match parent {
                Parent::Block(block) => {
                    let item = match edge {
                        Edge::BindingRoot { item, .. } | Edge::BindingAllocationLength { item, .. }
                        | Edge::QueryAllocationPlaceholder { item, .. } | Edge::ExpressionItem { item }
                        | Edge::FinalOutput { item, .. } | Edge::AssignmentRhs { item, .. }
                        | Edge::AssignmentDestination { item, .. } => item,
                        _ => return None,
                    };
                    return Some(BlockPosition { block, item });
                }
                Parent::Expression(ordinal) | Parent::Place(ordinal) => {
                    let next = *self.occurrences.get(&ordinal)?;
                    if matches!(next.0, Parent::Expression(other) | Parent::Place(other)
                        if other.0 >= ordinal.0)
                    { return None; }
                    site = next;
                }
            }
        }
    }

    fn project_to_block(&self, block: BlockOrdinal, mut use_site: BlockPosition) -> Option<BlockPosition> {
        while use_site.block != block {
            let Some(ancestor) = self.blocks.get(&use_site.block)
                .and_then(|&entry| self.containing_item(entry)) else { return None; };
            if ancestor.block.0 >= use_site.block.0 { return None; }
            use_site = ancestor;
        }
        Some(use_site)
    }

    fn follows_allocation(&self, owner: BlockPosition, use_site: BlockPosition) -> bool {
        self.project_to_block(owner.block, use_site).is_some_and(|site| owner.item < site.item)
    }
}

impl<'a> InitializerCallNodes<'a> {
    pub(crate) fn enum_constructor(
        &self, expression: &ScalarExpression,
    ) -> Option<&'a (crate::ScalarEnumId, u32)> {
        self.enum_constructors.get(&std::ptr::from_ref(expression)).copied()
    }

    pub(crate) fn named_module_value(&self, expression: &ScalarExpression) -> Option<SourceSpan> {
        let InitializationName::Storage(InitializationStorage::Module(span)) =
            self.names.get(&std::ptr::from_ref(expression)).copied()?
        else {
            return None;
        };
        Some(SourceSpan::new(self.source.clone(), *span))
    }

    pub(crate) fn module_place_value(&self, place: &ScalarPlace) -> Option<SourceSpan> {
        let token = std::ptr::from_ref(place);
        if let Some(qualified) = self.imported_places.get(&token) {
            return Some((*qualified).clone());
        }
        let InitializationStorage::Module(span) = self.read_roots.get(&token).copied()? else { return None; };
        Some(SourceSpan::new(self.source.clone(), *span))
    }

    pub(in crate::scalar) fn is_exact_null(&self, expression: &ScalarExpression) -> bool {
        matches!(self.names.get(&std::ptr::from_ref(expression)).copied(), Some(InitializationName::Null))
    }

    pub(crate) fn indirect_signature(
        &self, expression: &ScalarExpression,
    ) -> Option<(&'a [ScalarType], &'a ScalarOutputSequence)> {
        let signature = self.call_signatures.get(&std::ptr::from_ref(expression))?;
        Some((&signature.parameters, &signature.outputs))
    }

    pub(crate) fn checked_argument_types(
        &self,
        call: &ScalarExpression,
    ) -> Option<&'a [ScalarType]> {
        self.call_signatures.get(&std::ptr::from_ref(call))
            .map(|signature| signature.parameters.as_slice())
    }

    pub(crate) fn checked_branch_outputs(&self, expression: &ScalarExpression) -> Option<&'a [ScalarType]> {
        self.branch_outputs.get(&std::ptr::from_ref(expression)).copied()
    }

    pub(crate) fn checked_value_projection(
        &self, expression: &ScalarExpression,
    ) -> Option<(&'a ScalarStructFieldId, &'a ScalarType)> {
        self.value_projections.get(&std::ptr::from_ref(expression)).copied()
    }

    pub(crate) fn is_module_root_allocator(&self, expression: &ScalarExpression) -> bool {
        self.module_allocator_roots.contains(&std::ptr::from_ref(expression))
    }

    pub(crate) fn introduced_module_place(&self, place: &ScalarPlace) -> Option<&SourceIdentity> {
        self.module_introductions.contains(&std::ptr::from_ref(place)).then_some(self.source)
    }

    pub(in crate::scalar) fn bind(
        region: &'a ModuleInitializationRegion,
        items: &'a [ScalarItem],
    ) -> Result<Self, String> {
        let ModuleInitializationDetail::Occurrences(topology) = &region.detail else {
            return Err(format!(
                "internal error: missing initializer call topology for {:?}",
                region.source,
            ));
        };
        let mut nodes = Self {
            source: &region.source,
            targets: HashMap::with_capacity(topology.calls.len()),
            members: HashMap::with_capacity(topology.identities.members.len()),
            enum_constructors: HashMap::new(),
            call_signatures: HashMap::new(),
            names: HashMap::new(),
            read_roots: HashMap::new(),
            imported_places: HashMap::new(),
            float_types: HashMap::new(),
            integer_mode_types: HashMap::new(),
            value_projections: HashMap::new(),
            generated_array_types: HashMap::new(),
            branch_outputs: HashMap::new(),
            integer_conversion_sources: HashMap::new(),
            ordered_comparison_operands: HashMap::new(),
            module_introductions: std::collections::HashSet::new(),
            module_allocator_roots: region.steps.iter().filter_map(|step| {
                let ScalarItem::Binding(binding) = items.get(step.item)? else { return None; };
                Some(binding.receivers.iter().filter_map(|receiver| receiver.allocator.as_ref().map(std::ptr::from_ref)))
            }).flatten().collect(),
            lexical_constructions: Vec::new(),
            checked_local_arrays: HashSet::new(),
            checked_local_indexes: HashMap::new(),
            checked_immediate_element_addresses: HashMap::new(),
            module_addresses: HashMap::new(),
            module_callable_values: HashMap::new(),
            module_destinations: HashMap::new(),
            items: PhantomData,
        };
        let mut bind_call = |ordinal: OccurrenceOrdinal, expression: &'a ScalarExpression| {
            if matches!(expression, ScalarExpression::Member { .. }) {
                use super::super::reference::InitializerMemberRequirement;
                let InitializerMemberRequirement::Token(span) =
                    topology.occurrences[ordinal.0].initializer_member
                else {
                    return Err(format!(
                        "internal error: missing initializer member token in {:?} (occurrence {})",
                        region.source, ordinal.0
                    ));
                };
                let missing = |fact| {
                    format!("internal error: missing initializer member {fact} in {:?} at {}..{} (occurrence {})", region.source, span.start, span.end, ordinal.0)
                };
                let identity = topology
                    .identities
                    .members
                    .get(&ordinal)
                    .ok_or_else(|| missing("identity"))?;
                let ty = topology
                    .structure
                    .checked_types
                    .expressions
                    .get(&ordinal)
                    .ok_or_else(|| missing("type"))?;
                nodes.members.insert(
                    std::ptr::from_ref(expression),
                    BoundInitializerMember { identity, ty },
                );
                return Ok(());
            }
            let target = topology
                .call_targets
                .get(&ordinal)
                .ok_or_else(|| topology.missing_call_target(&region.source, ordinal))?;
            if matches!(target, ModuleInitializationCallTarget::Core(
                CoreOperationId::IntTrunc | CoreOperationId::IntExtend
                | CoreOperationId::UintToFloat | CoreOperationId::SintToFloat
            )) {
                if let (ScalarExpression::Call { arguments, .. }, Some(signature)) =
                    (expression, topology.checked_call_signatures.get(&ordinal))
                {
                    if let ([operand], [source]) = (arguments.as_slice(), signature.parameters.as_slice()) {
                        nodes.integer_conversion_sources.insert(std::ptr::from_ref(operand), source);
                    }
                }
            }
            let address = std::ptr::from_ref(expression);
            if matches!(target, ModuleInitializationCallTarget::CallableBinding(_)
                    | ModuleInitializationCallTarget::CallableField { .. }) {
                if let Some(signature) = topology.checked_call_signatures.get(&ordinal) {
                    nodes.call_signatures.insert(address, signature);
                }
            }
            nodes.targets.insert(address, (ordinal.0, target));
            Ok(())
        };
        let record_initializer_places = topology.identities.roots.iter().any(|(place, root)| {
            matches!(root, InitializationStorage::Lexical(_))
                && matches!(topology.structure.checked_types.places.get(place),
                    Some(ScalarType::RuntimeArray { element, .. }) if ordinary_value(element))
        });
        let mut indexed_reads = HashSet::new();
        let mut immediate_shared_reads = HashMap::new();
        let mut named_shared_reads = HashMap::new();
        let mut bind_type = |ordinal, expression: &'a ScalarExpression| {
            use super::super::BinaryOperator;
            if let Some(constructor) = topology.structure.enum_constructors.get(&ordinal) {
                nodes.enum_constructors.insert(std::ptr::from_ref(expression), constructor);
            }
            if let Some(identity) = topology.identities.names.get(&ordinal) {
                nodes.names.insert(std::ptr::from_ref(expression), identity);
            }
            if matches!(expression, ScalarExpression::Match { .. } | ScalarExpression::If { .. }) {
                if let Some(row) = topology.structure.conditional_output_projections.get(&ordinal) {
                    nodes.branch_outputs.insert(std::ptr::from_ref(expression), &row.types);
                }
            }
            if let ScalarExpression::Binary { operator, left, .. } = expression {
                if matches!(operator, BinaryOperator::IntegerMode(..)) {
                    if let Some(ty) = topology.structure.checked_types.expressions.get(&ordinal) {
                        nodes.integer_mode_types.insert(std::ptr::from_ref(expression), ty);
                    }
                }
                if matches!(operator, BinaryOperator::Less | BinaryOperator::LessEqual
                    | BinaryOperator::Greater | BinaryOperator::GreaterEqual)
                {
                    if let Some(Node::Expression(lhs)) =
                        topology.structure.edges.get(&(Parent::Expression(ordinal), Edge::BinaryLeft))
                    {
                        if let Some(ty) = topology.structure.checked_types.expressions.get(lhs) {
                            nodes.ordered_comparison_operands.insert(std::ptr::from_ref(left.as_ref()), ty);
                        }
                    }
                }
            }
            if let Some(field) = topology.structure.value_fields.get(&ordinal) {
                if let Some(ty) = topology.structure.checked_types.expressions.get(&ordinal) {
                    nodes.value_projections.insert(std::ptr::from_ref(expression), (field, ty));
                }
            }
            if matches!(expression, ScalarExpression::GeneratedArray { .. }) {
                if let Some(ty) = topology.structure.checked_types.expressions.get(&ordinal) {
                    nodes.generated_array_types.insert(std::ptr::from_ref(expression), ty);
                }
            }
            if matches!(expression, ScalarExpression::Name { .. })
                && matches!(topology.structure.checked_types.expressions.get(&ordinal), Some(ScalarType::Callable { .. }))
            {
                if let Some(InitializationName::Storage(InitializationStorage::Module(declaration))) =
                    topology.identities.names.get(&ordinal)
                {
                    nodes.module_callable_values.insert(std::ptr::from_ref(expression),
                        SourceSpan::new(region.source.clone(), *declaration));
                }
            }
            if matches!(expression, ScalarExpression::CheckedAddress { .. }) {
                if let Some(Node::Place(place)) = topology.structure.edges.get(&(
                    Parent::Expression(ordinal), Edge::ExpressionPlace,
                )) {
                    if let Some(declaration) = topology.structure.module_address_declaration(*place) {
                        nodes.module_addresses.insert(std::ptr::from_ref(expression), declaration);
                    }
                }
            }
            if record_initializer_places {
                match expression {
                    ScalarExpression::IndexedRead { place: ScalarPlace::Index { base, .. }, .. }
                        if matches!(base.as_ref(), ScalarPlace::Name { .. }) =>
                    {
                        indexed_reads.insert(ordinal);
                    }
                    ScalarExpression::Dereference { place: ScalarPlace::Dereference { pointer, .. }, .. }
                        if matches!(pointer.as_ref(), ScalarExpression::CheckedAddress {
                            mutability: crate::scalar::ScalarReferenceMutability::Shared,
                            place: ScalarPlace::Index { base, .. }, ..
                        } if matches!(base.as_ref(), ScalarPlace::Name { .. })) =>
                    {
                        let edges = &topology.structure.edges;
                        if let Some(Node::Place(deref)) = edges.get(&(Parent::Expression(ordinal), Edge::ExpressionPlace)) {
                            if let Some(Node::Expression(address)) = edges.get(&(Parent::Place(*deref), Edge::DereferencePointer)) {
                                immediate_shared_reads.insert(*address, (*deref, ordinal, std::ptr::from_ref(pointer.as_ref())));
                            }
                        }
                    }
                    ScalarExpression::Dereference { place: ScalarPlace::Dereference { pointer, .. }, .. }
                        if matches!(pointer.as_ref(), ScalarExpression::Name { .. }) =>
                    {
                        let edges = &topology.structure.edges;
                        if let Some(Node::Place(deref)) = edges.get(&(Parent::Expression(ordinal), Edge::ExpressionPlace)) {
                            if let Some(Node::Expression(name)) = edges.get(&(Parent::Place(*deref), Edge::DereferencePointer)) {
                                named_shared_reads.insert(*name, (*deref, ordinal));
                            }
                        }
                    }
                    _ => {}
                }
            }
            if matches!(expression, ScalarExpression::Float { .. }) {
                if let Some(ty @ (ScalarType::F32 | ScalarType::F64)) =
                    topology.structure.checked_types.expressions.get(&ordinal)
                {
                    nodes.float_types.insert(std::ptr::from_ref(expression), ty);
                }
            }
        };
        let mut bind_named_place = |ordinal, place: &'a ScalarPlace| {
            if let Some(root) = topology.identities.roots.get(&ordinal) {
                nodes.read_roots.insert(std::ptr::from_ref(place), root);
            }
            if matches!(topology.identities.destinations.get(&ordinal), Some(InitializationDestination::IntroduceModule(_))) {
                nodes.module_introductions.insert(std::ptr::from_ref(place));
            }
        };
        let mut proof = CallableProofNodes {
            initializer_bindings: record_initializer_places || !topology.structure.module_callable_writes.is_empty(),
            initializer_lexical_calls: Some(&topology.lexical_calls),
            ..Default::default()
        };
        Binder {
            structure: &topology.structure,
            source: &region.source,
            region: "initializer",
            bind_call: &mut bind_call,
            bind_type: Some(&mut bind_type),
            bind_named_place: Some(&mut bind_named_place),
            proof_nodes: Some(&mut proof),
        }
        .initializer_items(region, items)?;
        let imported = topology.structure.fallible_module_uses.iter()
            .filter(|(site, _)| site.source != region.source)
            .flat_map(|(site, uses)| uses.iter().map(move |ordinal| (*ordinal, site)))
            .collect::<HashMap<_, _>>();
        nodes.imported_places = proof.places
            .iter().filter_map(|(&key, &occurrence)|
                imported.get(&occurrence).map(|site| (key, *site))).collect();
        nodes.lexical_constructions = std::mem::take(&mut proof.lexical_constructions);
        if proof.initializer_bindings {
            nodes.module_destinations.extend(proof.places.iter().filter_map(|(&place, ordinal)| {
                let InitializationDestination::Existing(InitializationStorage::Module(declaration)) =
                    topology.identities.destinations.get(ordinal)? else { return None; };
                Some((place, SourceSpan::new(region.source.clone(), *declaration)))
            }));
            if record_initializer_places {
                nodes.collect_local_array_indexes(topology, proof, &indexed_reads, &immediate_shared_reads, &named_shared_reads);
            }
        }
        if nodes.targets.len() != topology.calls.len() {
            return Err(format!(
                "internal error: initializer call topology does not match canonical items in {:?}",
                region.source,
            ));
        }
        Ok(nodes)
    }

    pub(crate) fn lexical_constructions(&self) -> &[AuthoredLexicalOccurrence<'a>] {
        &self.lexical_constructions
    }

    pub(crate) fn checked_generated_array_type(&self, expression: &ScalarExpression) -> Option<&'a ScalarType> {
        self.generated_array_types.get(&std::ptr::from_ref(expression)).copied()
    }

    pub(crate) fn checked_integer_mode_type(&self, expression: &ScalarExpression) -> Option<&'a ScalarType> {
        self.integer_mode_types.get(&std::ptr::from_ref(expression)).copied()
    }

    fn collect_local_array_indexes(
        &mut self,
        topology: &'a ModuleInitializationTopology,
        nodes: CallableProofNodes<'a>,
        indexed_reads: &HashSet<OccurrenceOrdinal>,
        immediate_shared_reads: &HashMap<OccurrenceOrdinal, (OccurrenceOrdinal, OccurrenceOrdinal, *const ScalarExpression)>,
        named_shared_reads: &HashMap<OccurrenceOrdinal, (OccurrenceOrdinal, OccurrenceOrdinal)>,
    ) {
        let structure = &topology.structure;
        let mut rejected = HashSet::new();
        let mut holder_uses = HashMap::<ByteSpan, Vec<_>>::new();
        for (&ordinal, identity) in &topology.identities.names {
            if let InitializationName::Storage(InitializationStorage::Lexical(local)) = identity {
                rejected.insert(local.declaration_span);
                if !nodes.initializer_shared_holders.is_empty() {
                    holder_uses.entry(local.declaration_span).or_default().push((ordinal, *local));
                }
            }
        }
        let mut non_read_holders = HashSet::new();
        for destination in topology.identities.destinations.values() {
            if let InitializationDestination::Existing(InitializationStorage::Lexical(local)) = destination {
                rejected.insert(local.declaration_span);
                non_read_holders.insert(local.declaration_span);
            }
        }
        for member in topology.identities.members.values() {
            if let InitializationMember::Field { receiver: InitializationStorage::Lexical(local), .. } = member {
                rejected.insert(local.declaration_span);
                non_read_holders.insert(local.declaration_span);
            }
        }
        let mut sites = InitializerLexicalSites::default();
        let mut indexed_bases = HashMap::new();
        for (&(parent, edge), &node) in &structure.edges {
            match node {
                Node::Block(block) => { sites.blocks.insert(block, (parent, edge)); }
                Node::Expression(ordinal) | Node::Place(ordinal) => {
                    sites.occurrences.insert(ordinal, (parent, edge));
                }
            }
            if let (Parent::Place(index), Edge::PlaceBase, Node::Place(base)) = (parent, edge, node) {
                indexed_bases.insert(base, index);
            }
        }
        // A stored shared reference may stay only in its one lexical
        // initializer. Every qualified use must be a scalar pointee read
        // dominated by that initializer; no reference value can be forwarded.
        if !nodes.initializer_shared_holders.is_empty() {
            non_read_holders.extend(topology.identities.roots.values().filter_map(|root| match root {
                InitializationStorage::Lexical(local) => Some(local.declaration_span),
                _ => None,
            }));
        }
        let mut holder_addresses = HashMap::new();
        for holder in nodes.initializer_shared_holders {
            let position = match nodes.bindings.get(&std::ptr::from_ref(holder)) {
                Some(position) if position.block != structure.root => *position,
                _ => continue,
            };
            let [receiver] = holder.receivers.as_slice() else { continue };
            if non_read_holders.contains(&receiver.name_span) { continue; }
            let ScalarType::CheckedReference { mutability: crate::scalar::ScalarReferenceMutability::Shared, inner } = &receiver.ty
                else { continue };
            let Some(&address) = nodes.expressions.get(&std::ptr::from_ref(&holder.value)) else { continue };
            if !ordinary_value(inner) || structure.checked_types.expressions.get(&address) != Some(&receiver.ty)
                || structure.edges.get(&(Parent::Block(position.block), Edge::BindingRoot { item: position.item, output: 0 }))
                    != Some(&Node::Expression(address))
            { continue; }
            let Some(uses) = holder_uses.get(&receiver.name_span) else { continue };
            if uses.iter().all(|&(name, local)| {
                let Some(&(deref, read)) = named_shared_reads.get(&name) else { return false };
                let site = sites.occurrences.get(&read).and_then(|&parent| sites.containing_item(parent));
                structure.blocks.get(position.block.0).is_some_and(|block| block.span == local.block_span)
                    && structure.checked_types.expressions.get(&name) == Some(&receiver.ty)
                    && structure.checked_types.places.get(&deref) == Some(inner.as_ref())
                    && structure.checked_types.expressions.get(&read) == Some(inner.as_ref())
                    && site.is_some_and(|site| sites.follows_allocation(position, site))
            }) {
                holder_addresses.insert(address, position);
            }
        }
        let places = nodes.places.into_iter().map(|(place, ordinal)| (ordinal, place)).collect::<HashMap<_, _>>();
        let mut scalar_assignment_groups = HashMap::new();
        let mut candidates = Vec::new();
        for (&base, &root) in &topology.identities.roots {
            let InitializationStorage::Lexical(local) = root else { continue };
            let exact = (|| {
                let &index = indexed_bases.get(&base)?;
                let Node::Expression(selector) = *structure.edges.get(&(Parent::Place(index), Edge::PlaceIndex))?
                    else { return None };
                let ScalarType::RuntimeArray { element, .. } = structure.checked_types.places.get(&base)?
                    else { return None };
                if !ordinary_value(element)
                    || structure.checked_types.places.get(&index) != Some(element.as_ref())
                    || structure.checked_types.expressions.get(&selector) != Some(&ScalarType::U64)
                { return None; }
                let &(parent, edge) = sites.occurrences.get(&index)?;
                let mut stored_holder = None;
                let mut writes = false;
                let immediate_address = match (parent, edge) {
                    (Parent::Block(block), Edge::AssignmentDestination { item, destination }) => {
                        let group = topology.assignments.get(&(block, item))?;
                        let destinations = group.destinations().as_slice();
                        if destinations.get(destination)?.destination != index
                            || group.projected_outputs().len() != 0
                        { return None; }
                        if destinations.len() == 1 {
                            if group.rhs_evaluations().len() != 1 { return None; }
                        } else if !*scalar_assignment_groups.entry((block, item)).or_insert_with(|| {
                            let evaluations = group.rhs_evaluations().as_slice();
                            evaluations.len() == destinations.len()
                                && destinations.iter().zip(evaluations).enumerate().all(|(lane, (slot, input))| {
                                    let AssignmentReplacement::Resolved(ty) = &slot.replacement else { return false };
                                    slot.position == lane && input.position == lane
                                        && ordinary_value(ty)
                                        && structure.checked_types.places.get(&slot.destination) == Some(ty)
                                        && structure.checked_types.expressions.get(&input.expression) == Some(ty)
                                        && structure.edges.get(&(parent, Edge::AssignmentRhs { item, output: lane }))
                                            == Some(&Node::Expression(input.expression))
                                        && structure.edges.get(&(parent, Edge::AssignmentDestination { item, destination: lane }))
                                            == Some(&Node::Place(slot.destination))
                                        && (matches!(
                                            topology.identities.destinations.get(&slot.destination),
                                            Some(InitializationDestination::Existing(InitializationStorage::Lexical(_)))
                                        ) || {
                                            let place = Parent::Place(slot.destination);
                                            matches!(
                                                structure.edges.get(&(place, Edge::PlaceBase)),
                                                Some(Node::Place(base)) if matches!(
                                                    topology.identities.roots.get(base),
                                                    Some(InitializationStorage::Lexical(_))
                                                )
                                            ) && matches!(
                                                structure.edges.get(&(place, Edge::PlaceIndex)),
                                                Some(Node::Expression(_))
                                            )
                                        })
                                })
                        }) { return None; }
                        writes = true;
                        None
                    }
                    (Parent::Expression(ordinal), Edge::ExpressionPlace) if indexed_reads.contains(&ordinal)
                        && structure.checked_types.expressions.get(&ordinal) == Some(element.as_ref()) => None,
                    (Parent::Expression(address), Edge::ExpressionPlace) if holder_addresses.contains_key(&address)
                        && matches!(structure.checked_types.expressions.get(&address),
                            Some(ScalarType::CheckedReference { mutability: crate::scalar::ScalarReferenceMutability::Shared, inner })
                            if inner.as_ref() == element.as_ref()) => {
                        stored_holder = holder_addresses.get(&address).copied();
                        None
                    }
                    (Parent::Expression(address), Edge::ExpressionPlace) => {
                        // The canonical address expression has only this one
                        // exact, immediate read consumer. Nothing can store,
                        // return, forward, or outlive the checked element loan.
                        let &(deref, read, expression) = immediate_shared_reads.get(&address)?;
                        let ty = structure.checked_types.expressions.get(&address)?;
                        if structure.checked_types.places.get(&deref) != Some(element.as_ref())
                            || structure.checked_types.expressions.get(&read) != Some(element.as_ref())
                            || !matches!(ty, ScalarType::CheckedReference {
                                mutability: crate::scalar::ScalarReferenceMutability::Shared, inner,
                            } if inner.as_ref() == element.as_ref())
                        { return None; }
                        Some((expression, ty))
                    }
                    _ => return None,
                };
                Some((local, sites.containing_item((parent, edge))?, *places.get(&index)?, *places.get(&base)?, immediate_address, stored_holder, writes))
            })();
            if let Some(candidate) = exact { candidates.push(candidate); }
            else { rejected.insert(local.declaration_span); }
        }
        // The qualified owner must be the original lexical allocation.
        // Each use must follow it in its block or in a dominated descendant. Never treat a spelling or
        // a coincident byte capacity as authority to enroll another binding.
        let mut owners = HashMap::new();
        for binding_node in nodes.initializer_allocations {
            let binding = std::ptr::from_ref(binding_node);
            let Some(position) = nodes.bindings.get(&binding) else { continue };
            let Some(region) = structure.blocks.get(position.block.0) else { continue };
            let Some(Node::Expression(length)) = structure.edges.get(&(
                Parent::Block(position.block), Edge::BindingAllocationLength { item: position.item, position: 0 },
            )) else { continue };
            if structure.checked_types.expressions.get(length) != Some(&ScalarType::U64) { continue; }
            let [receiver] = binding_node.receivers.as_slice() else { continue };
            if !binding_node.is_allocation || !matches!(&receiver.ty,
                ScalarType::RuntimeArray { element, .. } if ordinary_value(element))
            { continue; }
            if owners.insert(receiver.name_span, (binding, position, region.span)).is_some() {
                rejected.insert(receiver.name_span);
            }
        }
        for &(local, site, _, _, _, _, _) in &candidates {
            if !owners.get(&local.declaration_span).is_some_and(|(_, position, span)|
                *span == local.block_span && sites.follows_allocation(**position, site))
            { rejected.insert(local.declaration_span); }
        }
        let mut owner_writes = HashMap::<ByteSpan, Vec<BlockPosition>>::new();
        for &(local, site, _, _, _, _, writes) in &candidates {
            if writes { owner_writes.entry(local.declaration_span).or_default().push(site); }
        }
        for &(local, _, _, _, _, holder, _) in &candidates {
            let Some(holder) = holder else { continue };
            // Until a precise last-use analysis exists at initialization,
            // keep the array unmodified for the holder's entire lexical
            // lifetime. Earlier writes may initialize its scalar element.
            if owner_writes.get(&local.declaration_span).is_some_and(|writes| writes.iter().any(|&write|
                !sites.follows_allocation(write, holder)
                    && !sites.project_to_block(holder.block, write).is_some_and(|site| site.item < holder.item)))
            { rejected.insert(local.declaration_span); }
        }
        for (local, _, index, base, immediate_address, _, _) in candidates {
            if rejected.contains(&local.declaration_span) { continue; }
            self.checked_local_arrays.insert(owners[&local.declaration_span].0);
            self.checked_local_indexes.insert(index, (base, local.declaration_span));
            if let Some((expression, ty)) = immediate_address {
                self.checked_immediate_element_addresses.insert(expression, ty);
            }
        }
    }

    pub(crate) fn checked_local_array(&self, binding: &ScalarBinding) -> bool {
        self.checked_local_arrays.contains(&std::ptr::from_ref(binding))
    }

    pub(crate) fn module_address_declaration(&self, expression: &ScalarExpression) -> Option<&'a SourceSpan> {
        self.module_addresses.get(&std::ptr::from_ref(expression)).copied()
    }

    pub(crate) fn module_callable_value(&self, expression: &ScalarExpression) -> Option<&SourceSpan> {
        self.module_callable_values.get(&std::ptr::from_ref(expression))
    }

    pub(crate) fn module_destination(&self, place: &ScalarPlace) -> Option<&SourceSpan> {
        self.module_destinations.get(&std::ptr::from_ref(place))
    }

    pub(crate) fn checked_local_index(&self, projection: &ScalarPlace, base: &ScalarPlace) -> Option<ByteSpan> {
        let &(expected, declaration) = self.checked_local_indexes.get(&std::ptr::from_ref(projection))?;
        (expected == std::ptr::from_ref(base)).then_some(declaration)
    }

    pub(crate) fn checked_immediate_element_address_type(&self, expression: &ScalarExpression) -> Option<&'a ScalarType> {
        self.checked_immediate_element_addresses.get(&std::ptr::from_ref(expression)).copied()
    }

    pub(crate) fn checked_float_type(&self, expression: &ScalarExpression) -> Option<&'a ScalarType> {
        self.float_types.get(&std::ptr::from_ref(expression)).copied()
    }

    pub(crate) fn checked_ordered_comparison_operand(
        &self,
        operand: &ScalarExpression,
    ) -> Option<&'a ScalarType> {
        self.ordered_comparison_operands.get(&std::ptr::from_ref(operand)).copied()
    }

    pub(crate) fn checked_integer_conversion_source(
        &self,
        operand: &ScalarExpression,
    ) -> Option<&'a ScalarType> {
        self.integer_conversion_sources.get(&std::ptr::from_ref(operand)).copied()
    }

    pub(crate) fn target(
        &self,
        expression: &ScalarExpression,
    ) -> Result<&'a ModuleInitializationCallTarget, String> {
        self.bound_call(expression).map(|(_, target)| target)
    }

    pub(crate) fn bound_call(
        &self,
        expression: &ScalarExpression,
    ) -> Result<(usize, &'a ModuleInitializationCallTarget), String> {
        self.targets
            .get(&std::ptr::from_ref(expression))
            .copied()
            .ok_or_else(|| {
                let span = expression_span(expression);
                format!(
                    "internal error: missing canonical initializer call node in {:?} at {}..{}",
                    self.source, span.start, span.end,
                )
            })
    }

    pub(crate) fn member(
        &self,
        expression: &ScalarExpression,
    ) -> Result<BoundInitializerMember<'a>, String> {
        self.members
            .get(&std::ptr::from_ref(expression))
            .copied()
            .ok_or_else(|| {
                let ScalarExpression::Member { name_span, .. } = expression else {
                    unreachable!("member expression")
                };
                format!(
                    "internal error: missing canonical initializer member node in {:?} at {}..{}",
                    self.source, name_span.start, name_span.end
                )
            })
    }
}
use crate::scalar::reference::self_tail::checked::CheckedForwardingProof;
use crate::scalar::{CfgPointId, ScalarReferenceCfg};

#[derive(Clone, Copy)]
pub(crate) enum AuthoredLexicalOccurrence<'a> {
    Declaration(&'a crate::ScalarFunction),
    Literal(&'a crate::scalar::ScalarCallableLiteral, &'a ScalarType),
}

impl<'a> AuthoredLexicalOccurrence<'a> {
    pub(crate) fn body(self) -> &'a ScalarBlock {
        match self {
            Self::Declaration(function) => &function.body,
            Self::Literal(literal, _) => &literal.body,
        }
    }

    pub(crate) fn span(self) -> wosy_syntax::ByteSpan {
        match self {
            Self::Declaration(function) => function.span,
            Self::Literal(literal, _) => literal.span,
        }
    }

    pub(crate) fn signature(self) -> &'a ScalarType {
        match self {
            Self::Declaration(function) => &function.signature,
            Self::Literal(_, signature) => signature,
        }
    }
}

pub(crate) struct CallableBodyCallNodes<'a> {
    original_read_body: Option<super::super::static_calls::OriginalReadBody<'a>>,
    source: &'a SourceIdentity,
    targets: HashMap<*const ScalarExpression, &'a ResolvedCallTarget>,
    self_tail_candidates: HashMap<*const ScalarExpression, &'a ScalarExpression>,
    checked_self_tail: Option<(&'a ScalarExpression, CheckedForwardingProof)>,
    expression_types: HashMap<*const ScalarExpression, &'a ScalarType>,
    named_place_roots: HashMap<*const ScalarPlace, &'a NamedPlaceRootIdentity>,
    proof_nodes: CallableProofNodes<'a>,
    scalar_self_tail_types: bool,
    body: PhantomData<&'a ScalarBlock>,
}

#[derive(Default)]
struct CallableProofNodes<'a> {
    calls: Option<&'a FunctionCallSites>,
    initializer_bindings: bool,
    initializer_lexical_calls: Option<&'a HashMap<ByteSpan, FunctionCallSites>>,
    runtime_match_binding: Option<usize>,
    initializer_allocations: Vec<&'a ScalarBinding>,
    initializer_shared_holders: Vec<&'a ScalarBinding>,
    expressions: HashMap<*const ScalarExpression, OccurrenceOrdinal>,
    places: HashMap<*const ScalarPlace, OccurrenceOrdinal>,
    bindings: HashMap<*const ScalarBinding, BlockPosition>,
    blocks: HashMap<*const ScalarBlock, BlockOrdinal>,
    final_outputs: HashMap<*const ScalarExpression, usize>,
    lexical_constructions: Vec<AuthoredLexicalOccurrence<'a>>,
    callable_array_statements: std::collections::HashSet<*const ScalarAssignment>,
    indexed_callable_roots: std::collections::HashSet<*const ScalarPlace>,
}

impl<'a> CallableProofNodes<'a> {
    fn tracks_lexical_constructions(&self) -> bool {
        self.calls.is_some() || self.initializer_lexical_calls.is_some()
    }

    fn lexical_child(&self, span: ByteSpan) -> Option<&'a FunctionCallSites> {
        if let Some(calls) = self.calls {
            return calls.lexical_descendant(&[span]);
        }
        self.initializer_lexical_calls?.get(&span)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum InitializerFactsError {
    Noncanonical,
    Missing(&'static str),
    Malformed(&'static str),
    Unsupported(&'static str),
}

#[allow(dead_code)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum QualifiedInitializerStorage {
    Lexical {
        declaration: SourceSpan,
        block_span: ByteSpan,
    },
    Module(SourceSpan),
}

#[allow(dead_code)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum InitializerDestinationFacts {
    Existing(QualifiedInitializerStorage),
    Introduce(QualifiedInitializerStorage),
}

#[allow(dead_code)]
#[derive(Debug)]
pub(crate) struct CheckedInitializerCall<'a> {
    pub(crate) declaration: &'a SourceSpan,
    pub(crate) concrete: &'a ConcreteCallSelection,
    pub(crate) parameters: &'a [ScalarType],
    pub(crate) outputs: &'a [crate::ScalarOutput],
}

#[allow(dead_code)]
pub(crate) struct InitializerFacts<'a> {
    source: &'a SourceIdentity,
    region: &'a ModuleInitializationRegion,
    items: &'a [ScalarItem],
    topology: &'a ModuleInitializationTopology,
    nodes: CallableProofNodes<'a>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum InitializerOutputRoute {
    Primary,
    EvaluateSecondary,
    ProjectPrimary { output: usize },
}

#[allow(dead_code)]
#[derive(Debug)]
pub(crate) struct InitializerBindingOutput<'a> {
    pub(crate) destination: SourceSpan,
    pub(crate) ty: &'a ScalarType,
    pub(crate) route: InitializerOutputRoute,
}

#[allow(dead_code)]
impl<'a> InitializerFacts<'a> {
    pub(in crate::scalar) fn bind(
        region: &'a ModuleInitializationRegion,
        items: &'a [ScalarItem],
    ) -> Result<Self, InitializerFactsError> {
        use InitializerFactsError as Error;
        let ModuleInitializationDetail::Occurrences(topology) = &region.detail else {
            return Err(Error::Missing("initializer topology"));
        };
        let mut nodes = CallableProofNodes {
            initializer_bindings: true,
            ..Default::default()
        };
        let mut no_calls = |_: OccurrenceOrdinal, _: &'a ScalarExpression| Ok(());
        Binder {
            structure: &topology.structure,
            source: &region.source,
            region: "initializer facts",
            bind_call: &mut no_calls,
            bind_type: None,
            bind_named_place: None,
            proof_nodes: Some(&mut nodes),
        }
        .initializer_items(region, items)
        .map_err(|_| Error::Malformed("initializer topology"))?;
        Ok(Self {
            source: &region.source,
            region,
            items,
            topology,
            nodes,
        })
    }

    fn root_binding_item(&self, binding: &ScalarBinding) -> Result<usize, InitializerFactsError> {
        use InitializerFactsError as Error;
        let position = self
            .nodes
            .bindings
            .get(&std::ptr::from_ref(binding))
            .ok_or(Error::Noncanonical)?;
        if position.block != self.topology.structure.root
            || !matches!(self.items.get(position.item), Some(ScalarItem::Binding(stored)) if std::ptr::eq(stored, binding))
        {
            return Err(Error::Unsupported("initializer root declaration"));
        }
        Ok(position.item)
    }

    fn root_kind(&self, item: usize) -> Result<&'a BlockItemKind, InitializerFactsError> {
        use InitializerFactsError as Error;
        let structure = &self.topology.structure;
        let mut rows = structure
            .blocks
            .get(structure.root.0)
            .ok_or(Error::Missing("initializer root block"))?
            .items
            .iter()
            .filter(|row| row.position == item);
        let row = rows.next().ok_or(Error::Missing("initializer root item"))?;
        if rows.next().is_some() {
            return Err(Error::Malformed("initializer root item"));
        }
        Ok(&row.kind)
    }

    fn root_edge(
        &self,
        edge: Edge,
        expression: &ScalarExpression,
    ) -> Result<(), InitializerFactsError> {
        use InitializerFactsError as Error;
        let ordinal = self.expression(expression)?;
        let parent = Parent::Block(self.topology.structure.root);
        if self.topology.structure.edges.get(&(parent, edge)) != Some(&Node::Expression(ordinal))
            || self.metadata(ordinal)?.span != expression_span(expression)
        {
            return Err(Error::Malformed("initializer root expression"));
        }
        Ok(())
    }

    pub(crate) fn binding_output(
        &self,
        binding: &ScalarBinding,
        output: usize,
        call: &ScalarExpression,
    ) -> Result<InitializerBindingOutput<'a>, InitializerFactsError> {
        use InitializerFactsError as Error;
        let item = self.root_binding_item(binding)?;
        let BlockItemKind::Binding(region) = self.root_kind(item)? else {
            return Err(Error::Malformed("initializer binding row"));
        };
        let BindingInitialization::Outputs(outputs) = &region.initialization else {
            return Err(Error::Unsupported("initializer allocation binding"));
        };
        let arity = binding.receivers.len().max(1);
        if region.receivers().len() != arity || outputs.secondary.len() != arity - 1 {
            return Err(Error::Malformed("initializer receiver arity"));
        }
        let slot = region
            .receivers()
            .get(output)
            .ok_or(Error::Missing("initializer receiver slot"))?;
        let (name, span, ty) = if output == 0 {
            (&binding.name, binding.name_span, &binding.declared_type)
        } else {
            let receiver = &binding.receivers[output];
            (&receiver.name, receiver.name_span, &receiver.ty)
        };
        if slot.position != output || slot.name != *name || slot.span != span || slot.ty != *ty {
            return Err(Error::Malformed("initializer receiver slot"));
        }
        let (evaluation, ordinal, route) = if output == 0 {
            (0, outputs.primary, InitializerOutputRoute::Primary)
        } else {
            match outputs.secondary.get(output - 1) {
                Some(BindingOutput::Evaluate {
                    position,
                    expression,
                }) if *position == output => (
                    output,
                    *expression,
                    InitializerOutputRoute::EvaluateSecondary,
                ),
                Some(BindingOutput::ProjectPrimary { output: stored }) if *stored == output => (
                    0,
                    outputs.primary,
                    InitializerOutputRoute::ProjectPrimary { output },
                ),
                _ => return Err(Error::Malformed("initializer output route")),
            }
        };
        if output > 0
            && binding.output_origin == ScalarBindingOutputOrigin::IndependentExpressions
            && binding.output_values.get(output).is_none()
        {
            return Err(Error::Malformed("initializer secondary expression"));
        }
        let ast = match (route, binding.output_source(output)) {
            (
                InitializerOutputRoute::Primary | InitializerOutputRoute::EvaluateSecondary,
                ScalarBindingOutput::Evaluate(value),
            ) => value,
            (
                InitializerOutputRoute::ProjectPrimary { output: route },
                ScalarBindingOutput::ProjectPrimary { output: ast },
            ) if route == ast => &binding.value,
            _ => return Err(Error::Malformed("initializer output origin")),
        };
        if !std::ptr::eq(ast, call)
            || self.expression(call)? != ordinal
            || !matches!(call, ScalarExpression::Call { .. })
        {
            return Err(Error::Noncanonical);
        }
        self.root_edge(
            Edge::BindingRoot {
                item,
                output: evaluation,
            },
            call,
        )?;
        Ok(InitializerBindingOutput {
            destination: SourceSpan::new(self.source.clone(), slot.span),
            ty: &slot.ty,
            route,
        })
    }

    pub(crate) fn immediately_dispatched_call(
        &self,
        binding: &ScalarBinding,
        call: &ScalarExpression,
    ) -> Result<(), InitializerFactsError> {
        use InitializerFactsError as Error;
        let item = self.root_binding_item(binding)?;
        let mut rows = self
            .region
            .steps
            .iter()
            .enumerate()
            .filter(|(_, step)| step.item == item);
        let (index, step) = rows
            .next()
            .ok_or(Error::Missing("initializer binding dispatch"))?;
        if rows.next().is_some() || step.kind != ModuleInitializationStepKind::BindingInitialization
        {
            return Err(Error::Malformed("initializer binding dispatch"));
        }
        let next = self
            .region
            .steps
            .get(index + 1)
            .ok_or(Error::Missing("initializer next dispatch"))?;
        if next.kind != ModuleInitializationStepKind::ExecutableItem
            || !matches!(self.items.get(next.item), Some(ScalarItem::Executable(ScalarBlockItem::Expression(stored))) if std::ptr::eq(stored, call) && matches!(stored, ScalarExpression::Call { .. }))
        {
            return Err(Error::Unsupported("initializer next direct call"));
        }
        if self
            .region
            .steps
            .iter()
            .filter(|step| step.item == next.item)
            .count()
            != 1
            || !matches!(self.root_kind(next.item)?, BlockItemKind::Evaluation { expression } if *expression == self.expression(call)?)
        {
            return Err(Error::Malformed("initializer call dispatch"));
        }
        self.root_edge(Edge::ExpressionItem { item: next.item }, call)
    }

    fn expression(
        &self,
        expression: &ScalarExpression,
    ) -> Result<OccurrenceOrdinal, InitializerFactsError> {
        let ordinal = self
            .nodes
            .expressions
            .get(&std::ptr::from_ref(expression))
            .copied()
            .ok_or(InitializerFactsError::Noncanonical)?;
        if self.metadata(ordinal)?.role != OccurrenceRole::Expression {
            return Err(InitializerFactsError::Malformed(
                "initializer expression occurrence",
            ));
        }
        Ok(ordinal)
    }

    fn place(&self, place: &ScalarPlace) -> Result<OccurrenceOrdinal, InitializerFactsError> {
        let ordinal = self
            .nodes
            .places
            .get(&std::ptr::from_ref(place))
            .copied()
            .ok_or(InitializerFactsError::Noncanonical)?;
        if self.metadata(ordinal)?.role != OccurrenceRole::Place {
            return Err(InitializerFactsError::Malformed(
                "initializer place occurrence",
            ));
        }
        Ok(ordinal)
    }

    fn metadata(
        &self,
        ordinal: OccurrenceOrdinal,
    ) -> Result<&OccurrenceMetadata, InitializerFactsError> {
        self.topology
            .occurrences
            .get(ordinal.0)
            .ok_or(InitializerFactsError::Malformed("initializer occurrence"))
    }

    pub(crate) fn checked_direct_call(
        &self,
        expression: &ScalarExpression,
    ) -> Result<CheckedInitializerCall<'a>, InitializerFactsError> {
        use InitializerFactsError as Error;
        let ordinal = self.expression(expression)?;
        let ScalarExpression::Call { arguments, .. } = expression else {
            return Err(Error::Unsupported("initializer call shape"));
        };
        let target = self
            .topology
            .call_targets
            .get(&ordinal)
            .ok_or(Error::Missing("initializer call target"))?;
        let ModuleInitializationCallTarget::Direct {
            declaration,
            concrete,
        } = target
        else {
            return Err(Error::Unsupported("initializer callable target"));
        };
        if matches!(concrete, ConcreteCallSelection::Overload(selected) if !selected.substitutions.is_empty())
        {
            return Err(Error::Unsupported("initializer call specialization"));
        }
        let signature = self
            .topology
            .checked_call_signatures
            .get(&ordinal)
            .ok_or(Error::Missing("initializer call signature"))?;
        let consistent = match concrete {
            ConcreteCallSelection::Declaration => signature.overload.is_none(),
            ConcreteCallSelection::Overload(selected) => {
                signature.overload.as_ref() == Some(selected)
            }
        };
        if !consistent {
            return Err(Error::Malformed("initializer call selection"));
        }
        if signature.parameters.len() != arguments.len() {
            return Err(Error::Malformed("initializer call arity"));
        }
        Ok(CheckedInitializerCall {
            declaration,
            concrete,
            parameters: &signature.parameters,
            outputs: &signature.outputs.outputs,
        })
    }

    pub(crate) fn checked_expression_type(
        &self,
        expression: &ScalarExpression,
    ) -> Result<&'a ScalarType, InitializerFactsError> {
        let ordinal = self.expression(expression)?;
        self.topology
            .structure
            .checked_types
            .expressions
            .get(&ordinal)
            .ok_or(InitializerFactsError::Missing(
                "initializer expression type",
            ))
    }

    fn qualify(&self, storage: InitializationStorage) -> QualifiedInitializerStorage {
        match storage {
            InitializationStorage::Module(span) => {
                QualifiedInitializerStorage::Module(SourceSpan::new(self.source.clone(), span))
            }
            InitializationStorage::Lexical(local) => QualifiedInitializerStorage::Lexical {
                declaration: SourceSpan::new(self.source.clone(), local.declaration_span),
                block_span: local.block_span,
            },
        }
    }

    pub(crate) fn plain_name(
        &self,
        expression: &ScalarExpression,
    ) -> Result<QualifiedInitializerStorage, InitializerFactsError> {
        use InitializerFactsError as Error;
        let ordinal = self.expression(expression)?;
        if !matches!(expression, ScalarExpression::Name { .. })
            || !self.metadata(ordinal)?.requires_plain_name
        {
            return Err(Error::Unsupported("initializer plain name shape"));
        }
        match self.topology.identities.names.get(&ordinal) {
            Some(InitializationName::Storage(storage)) => Ok(self.qualify(*storage)),
            Some(InitializationName::Null) => Err(Error::Unsupported("initializer null")),
            None => Err(Error::Missing("initializer plain name")),
        }
    }

    pub(crate) fn named_place_root(
        &self,
        place: &ScalarPlace,
    ) -> Result<QualifiedInitializerStorage, InitializerFactsError> {
        use InitializerFactsError as Error;
        let ordinal = self.place(place)?;
        if !matches!(place, ScalarPlace::Name { .. })
            || !self.metadata(ordinal)?.requires_named_place_root
            || self
                .topology
                .structure
                .resolved_namespace_places
                .contains_key(&ordinal)
        {
            return Err(Error::Unsupported("initializer named root shape"));
        }
        let storage = self
            .topology
            .identities
            .roots
            .get(&ordinal)
            .ok_or(Error::Missing("initializer named root"))?;
        Ok(self.qualify(*storage))
    }

    pub(crate) fn direct_assignment_destination(
        &self,
        place: &ScalarPlace,
    ) -> Result<InitializerDestinationFacts, InitializerFactsError> {
        use InitializerFactsError as Error;
        let ordinal = self.place(place)?;
        if !matches!(place, ScalarPlace::Name { .. })
            || !self.metadata(ordinal)?.requires_direct_destination
        {
            return Err(Error::Unsupported(
                "initializer assignment destination shape",
            ));
        }
        let destination = self
            .topology
            .identities
            .destinations
            .get(&ordinal)
            .ok_or(Error::Missing("initializer assignment destination"))?;
        Ok(match *destination {
            InitializationDestination::Existing(storage) => {
                InitializerDestinationFacts::Existing(self.qualify(storage))
            }
            InitializationDestination::Introduce(local) => InitializerDestinationFacts::Introduce(
                self.qualify(InitializationStorage::Lexical(local)),
            ),
            InitializationDestination::IntroduceModule(span) => {
                InitializerDestinationFacts::Introduce(
                    self.qualify(InitializationStorage::Module(span)),
                )
            }
        })
    }
}

pub(in crate::scalar) struct InlineOwnedSelections {
    pub(in crate::scalar) calls: BTreeMap<usize, ByteSpan>,
    pub(in crate::scalar) direct: BTreeMap<usize, super::super::ReferenceBindingId>,
    pub(in crate::scalar) table_operations: BTreeSet<usize>,
}

impl<'a> CallableBodyCallNodes<'a> {
    pub(crate) fn enum_constructor(
        &self, expression: &ScalarExpression,
    ) -> Option<&'a (crate::ScalarEnumId, u32)> {
        let ordinal = self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        self.proof_nodes.calls?.structure.enum_constructors.get(ordinal)
    }

    pub(crate) fn indirect_signature(
        &self, expression: &ScalarExpression,
    ) -> Option<(&'a [ScalarType], &'a ScalarOutputSequence)> {
        let ordinal = self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        let signature = self.proof_nodes.calls?.checked_call_signatures.get(ordinal)?;
        Some((&signature.parameters, &signature.outputs))
    }

    pub(crate) fn block_ordinal(&self, block: &ScalarBlock) -> Option<usize> {
        self.proof_nodes.blocks.get(&std::ptr::from_ref(block)).map(|ordinal| ordinal.0)
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(crate) fn contextual_formal(&self) -> Option<(&'a crate::scalar::ReferenceBindingId, &'a ScalarType)> {
        self.proof_nodes.calls?.contextual_formal()
    }

    #[cfg(any(test, feature = "internal-checker"))]
    pub(crate) fn contextual_argument(&self, expression: &ScalarExpression) -> Option<(&'a crate::scalar::ReferenceBindingId, &'a ScalarType)> {
        let ordinal = *self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        self.proof_nodes.calls?.contextual_argument(ordinal)
    }

    pub(in crate::scalar) fn seal_original_read_body(
        &mut self, body: &ScalarBlock, seal: super::super::static_calls::OriginalReadBody<'a>,
    ) {
        if seal.matches(body) { self.original_read_body = Some(seal); }
    }

    /// Structural identity of this original ordinary scalar read. This
    /// does not certify a bound, resolve a helper, or authorize emission.
    #[allow(dead_code)] // Retained-helper integration is a separate phase.
    pub(crate) fn fixed_index_read(
        &self, expression: &ScalarExpression,
    ) -> Option<super::super::reference::FixedIndexReadShape<'a>> {
        self.original_read_body.as_ref()?;
        if !matches!(expression, ScalarExpression::IndexedRead { .. }) { return None; }
        let read = *self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        self.proof_nodes.calls?.fixed_index_read_shape(read)
    }

    /// Same structural query as Check uses, but borrowed from this one
    /// existing typed body. No non-null or ownership result is implied.
    #[allow(dead_code)]
    pub(crate) fn shared_checked_read(
        &self, expression: &ScalarExpression,
    ) -> Option<super::super::reference::SharedCheckedReadShape<'a>> {
        self.original_read_body.as_ref()?;
        if !matches!(expression, ScalarExpression::Dereference { .. }) { return None; }
        let read = *self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        self.proof_nodes.calls?.shared_checked_read_shape(read)
    }

    pub(crate) fn prepared_call_has_callful_arguments(&self, expression: &ScalarExpression) -> bool {
        let Some(calls) = self.proof_nodes.calls else { return false; };
        self.expression_ordinal(expression).is_some_and(|ordinal|
            calls.structure.callful_arguments.contains(&OccurrenceOrdinal(ordinal)))
    }

    pub(crate) fn expression_ordinal(&self, expression: &ScalarExpression) -> Option<usize> {
        self.proof_nodes
            .expressions
            .get(&std::ptr::from_ref(expression))
            .map(|ordinal| ordinal.0)
    }

    pub(crate) fn local_shared_call_closed(&self, expression: &ScalarExpression) -> bool {
        let Some(&ordinal) = self.proof_nodes.expressions.get(&std::ptr::from_ref(expression)) else { return false };
        self.proof_nodes.calls.is_some_and(|calls| calls.local_shared_call_families.get(&ordinal) == Some(&true))
    }

    pub(crate) fn is_callable_array_statement(&self, statement: &ScalarAssignment) -> bool {
        self.proof_nodes.callable_array_statements.contains(&std::ptr::from_ref(statement))
    }

    pub(crate) fn module_place_declaration(&self, place: &ScalarPlace) -> Option<&'a SourceSpan> {
        let NamedPlaceRootIdentity::ModuleValue(declaration) = self.named_place_root(place)? else { return None; };
        Some(declaration)
    }

    pub(crate) fn module_direct_destination(&self, place: &ScalarPlace) -> Option<&'a SourceSpan> {
        let DirectDestinationIdentity::Module(declaration) = self.direct_destination(place)? else { return None; };
        Some(declaration)
    }

    pub(crate) fn lexical_existing_destination_span(&self, place: &ScalarPlace) -> Option<ByteSpan> {
        match self.direct_destination(place)? {
            DirectDestinationIdentity::Existing(binding) => Some(binding.declaration_span),
            DirectDestinationIdentity::Module(_) | DirectDestinationIdentity::Introduce { .. } => None,
        }
    }

    pub(crate) fn callable_value_declaration(&self, expression: &ScalarExpression) -> Option<&'a SourceSpan> {
        let ordinal = *self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        match self.proof_nodes.calls?.prepared_plain_name(ordinal)? {
            super::super::reference::PlainNameIdentity::ModuleValue(declaration) => Some(declaration),
            _ => None,
        }
    }

    /// No generic ownership/ABI path may observe this private element layout.
    /// Check the existing canonical lexical occurrence census once per affected
    /// function, not once per owner. The only allowed root references are exact
    /// ordinary lexical snapshot initializers and the intrinsic extent read.
    pub(crate) fn generated_runtime_callable_uses_are_closed(
        &self, body: &ScalarBlock, owners: &std::collections::HashSet<ByteSpan>,
    ) -> bool {
        let Some(calls) = self.proof_nodes.calls else { return false; };
        let mut allowed = std::collections::HashSet::new();
        for item in &body.items {
            let expression = match item {
                super::super::ScalarBlockItem::LocalBinding(binding) => {
                    if matches!(binding.declared_type, ScalarType::Callable { .. })
                        && !binding.is_allocation && binding.fallible_assignment.is_none()
                        && binding.receivers.len() == 1
                    {
                        if let ScalarExpression::IndexedRead { place, .. } = &binding.value {
                            if let ScalarPlace::Index { base, .. } = place {
                                if matches!(base.as_ref(), ScalarPlace::Name { .. }) {
                                    allowed.insert(std::ptr::from_ref(base.as_ref()));
                                }
                            }
                        }
                    }
                    &binding.value
                }
                super::super::ScalarBlockItem::Expression(expression) => expression,
                super::super::ScalarBlockItem::Assignment(_) => continue,
                super::super::ScalarBlockItem::LocalFunction(_) => return false,
            };
            if self.targets.get(&std::ptr::from_ref(expression)).copied() == Some(&ResolvedCallTarget::Core(CoreOperationId::ArrayLen)) {
                if let ScalarExpression::Call { arguments, .. } = expression {
                    if let [ScalarExpression::CheckedAddress { place, mutability: crate::scalar::ScalarReferenceMutability::Shared, .. }] = arguments.as_slice() {
                        if matches!(place, ScalarPlace::Name { .. }) {
                            allowed.insert(std::ptr::from_ref(place));
                        }
                    }
                }
            }
        }
        !self.proof_nodes.expressions.values().any(|&ordinal|
            matches!(calls.prepared_plain_name(ordinal), Some(super::super::reference::PlainNameIdentity::Lexical(binding))
                if owners.contains(&binding.declaration_span)))
            && self.named_place_roots.iter().all(|(place, root)| !matches!(root,
                NamedPlaceRootIdentity::Lexical(binding) if owners.contains(&binding.declaration_span))
                || allowed.contains(place) || self.proof_nodes.indexed_callable_roots.contains(place))
            && !self.proof_nodes.places.values().any(|&ordinal|
                matches!(calls.prepared_direct_destination(ordinal), Some(DirectDestinationIdentity::Existing(binding))
                    if owners.contains(&binding.declaration_span)))
    }

    // Fixed private function-pointer tables may carry a hidden result
    // receipt only while the table and its lexical snapshots do not escape.
    pub(crate) fn inline_tree_selected_calls(
        &self, body: &ScalarBlock, tables: &std::collections::HashSet<ByteSpan>,
    ) -> Option<(std::collections::BTreeMap<usize, ByteSpan>, std::collections::BTreeSet<usize>)> {
        use super::super::anonymous_callable::{inline_tree_signature, same_inline_tree_signature};
        let selected = self.inline_owned_result_selected_calls(body, tables, inline_tree_signature,
            same_inline_tree_signature, false)?;
        Some((selected.calls, selected.table_operations))
    }

    pub(in crate::scalar) fn inline_owned_result_selected_calls(
        &self, body: &ScalarBlock, tables: &std::collections::HashSet<ByteSpan>,
        signature: impl Fn(&ScalarType) -> bool,
        same_signature: impl Fn(&ScalarType, &ScalarType) -> bool,
        admit_direct: bool,
    ) -> Option<InlineOwnedSelections> {
        let calls = self.proof_nodes.calls?;
        let mut snapshots = std::collections::HashMap::new();
        let mut selections = std::collections::HashSet::new();
        let mut table_operations = std::collections::BTreeSet::new();
        for item in &body.items {
            let ScalarBlockItem::LocalBinding(binding) = item else { continue; };
            let [receiver] = binding.receivers.as_slice() else { continue; };
            if tables.contains(&receiver.name_span) {
                let ScalarExpression::ArrayLiteral { elements, .. } = &binding.value else { return None; };
                table_operations.insert(self.expression_ordinal(&binding.value)?);
                for arm in elements {
                    if !matches!(arm, ScalarExpression::AnonymousCallable { .. }) { return None; }
                    table_operations.insert(self.expression_ordinal(arm)?);
                }
            }
            if binding.is_allocation || binding.fallible_assignment.is_some()
                || !signature(&receiver.ty)
            { continue; }
            let ScalarExpression::IndexedRead { place, .. } = &binding.value else { continue; };
            let ScalarPlace::Index { base, .. } = place else { continue; };
            let Some(NamedPlaceRootIdentity::Lexical(table)) = self.named_place_root(base) else { continue; };
            if !tables.contains(&table.declaration_span) { continue; }
            if !matches!(base.as_ref(), ScalarPlace::Name { .. })
                || self.binding_position(binding).is_none()
                || !self.checked_expression_type(&binding.value).is_some_and(|value|
                    same_signature(value, &receiver.ty))
                || snapshots.insert(receiver.name_span, table.declaration_span).is_some()
                || !selections.insert(std::ptr::from_ref(base.as_ref()))
            { return None; }
            selections.insert(std::ptr::from_ref(place));
            table_operations.insert(self.expression_ordinal(&binding.value)?);
        }
        let mut direct = BTreeMap::new();
        let mut direct_places = HashSet::new();
        let mut selected = BTreeMap::new();
        if admit_direct {
            for (&(parent, edge), &selection) in &calls.structure.edges {
                let (Parent::Expression(call), Edge::CallableSelection, Node::Expression(selection)) = (parent, edge, selection)
                    else { continue; };
                if !calls.structure.checked_types.expressions.get(&selection).is_some_and(&signature) { continue; }
                let Some(&Node::Place(place)) = calls.structure.edges.get(&(Parent::Expression(selection), Edge::ExpressionPlace))
                    else { continue; };
                let Some(&Node::Place(base)) = calls.structure.edges.get(&(Parent::Place(place), Edge::PlaceBase))
                    else { continue; };
                if !matches!(calls.structure.edges.get(&(Parent::Place(place), Edge::PlaceIndex)), Some(Node::Expression(_))) { continue; }
                let Some(NamedPlaceRootIdentity::Lexical(table)) = calls.prepared_named_place_root(base) else { continue; };
                if !tables.contains(&table.declaration_span) { continue; }
                if !direct_places.insert(base) || !direct_places.insert(place)
                    || selected.insert(call.0, table.declaration_span).is_some()
                    || direct.insert(call.0, table.clone()).is_some()
                { return None; }
                table_operations.insert(selection.0);
            }
        }
        let protected = |span: &ByteSpan| tables.contains(span) || snapshots.contains_key(span);
        if self.proof_nodes.expressions.values().any(|&ordinal|
            matches!(calls.prepared_plain_name(ordinal), Some(super::super::reference::PlainNameIdentity::Lexical(binding))
                if protected(&binding.declaration_span)))
            || self.named_place_roots.iter().any(|(place, root)| matches!(root,
                NamedPlaceRootIdentity::Lexical(binding) if protected(&binding.declaration_span) && !selections.contains(place)
                    && self.proof_nodes.places.get(place).is_none_or(|ordinal| !direct_places.contains(ordinal))))
            || self.proof_nodes.places.values().any(|&ordinal|
                matches!(calls.prepared_direct_destination(ordinal), Some(DirectDestinationIdentity::Existing(binding))
                    if protected(&binding.declaration_span)))
        { return None; }
        for (expression, target) in &self.targets {
            let ResolvedCallTarget::LocalCallable(binding) = target else { continue; };
            let Some(&table) = snapshots.get(&binding.declaration_span) else { continue; };
            if selected.insert(self.proof_nodes.expressions.get(expression)?.0, table).is_some() { return None; }
        }
        (!selected.is_empty()).then_some(InlineOwnedSelections { calls: selected, direct, table_operations })
    }

    pub(crate) fn proven_u64_index(&self, expression: &ScalarExpression) -> Option<u64> {
        let ordinal = self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        self.proof_nodes.calls?.structure.proven_index_values.get(ordinal).copied()
    }

    pub(crate) fn lexical_expression_declaration(&self, expression: &ScalarExpression) -> Option<ByteSpan> {
        Some(self.lexical_expression_binding(expression)?.declaration_span)
    }

    pub(crate) fn lexical_expression_binding(
        &self, expression: &ScalarExpression,
    ) -> Option<&'a super::super::ReferenceBindingId> {
        let ordinal = *self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        match self.proof_nodes.calls?.prepared_plain_name(ordinal)? {
            super::super::reference::PlainNameIdentity::Lexical(binding) => Some(binding),
            _ => None,
        }
    }

    pub(crate) fn is_root_block(&self, block: &ScalarBlock) -> bool {
        self.proof_nodes.calls.is_some_and(|calls|
            self.proof_nodes.blocks.get(&std::ptr::from_ref(block)) == Some(&calls.structure.root))
    }

    pub(crate) fn lexical_place_declaration(&self, place: &ScalarPlace) -> Option<ByteSpan> {
        let NamedPlaceRootIdentity::Lexical(binding) = self.named_place_root(place)? else {
            return None;
        };
        Some(binding.declaration_span)
    }

    pub(crate) fn existing_array_rebind_event(
        &self,
        cfg: &ScalarReferenceCfg,
        call: usize,
        destination: usize,
    ) -> Option<(CfgPointId, &'a super::super::ReferenceBindingId)> {
        let calls = self.proof_nodes.calls?;
        let DirectDestinationIdentity::Existing(binding) =
            calls.prepared_direct_destination(OccurrenceOrdinal(destination))?
        else { return None };
        Some((cfg.primary_call_point(OccurrenceOrdinal(call))?, binding))
    }

    pub(in crate::scalar) fn belongs_to(&self, calls: &FunctionCallSites, body: &ScalarBlock) -> bool {
        self.proof_nodes.calls.is_some_and(|bound| std::ptr::eq(bound, calls))
            && self.proof_nodes.blocks.get(&std::ptr::from_ref(body)) == Some(&calls.structure.root)
    }

    pub(crate) fn place_ordinal(&self, place: &ScalarPlace) -> Option<usize> {
        self.proof_nodes.places.get(&std::ptr::from_ref(place)).map(|ordinal| ordinal.0)
    }

    pub(crate) fn binding_position(&self, binding: &ScalarBinding) -> Option<(usize, usize)> {
        self.proof_nodes
            .bindings
            .get(&std::ptr::from_ref(binding))
            .map(|position| (position.block.0, position.item))
    }

    pub(in crate::scalar) fn bind(
        source: &'a SourceIdentity,
        body: &'a ScalarBlock,
        calls: &'a FunctionCallSites,
        checked_proof: Option<CheckedForwardingProof>,
    ) -> Result<Self, String> {
        let targets_by_ordinal: HashMap<_, _> = calls
            .call_occurrences
            .iter()
            .filter_map(|call| Some((call.ordinal, &calls.sites.get(call.site)?.target)))
            .chain(
                calls
                    .allocation_length_call_targets
                    .iter()
                    .map(|(&ordinal, target)| (ordinal, target)),
            )
            .collect();
        let mut nodes = Self {
            original_read_body: None,
            source,
            targets: HashMap::with_capacity(targets_by_ordinal.len()),
            self_tail_candidates: HashMap::with_capacity(calls.self_tail_candidates.len()),
            checked_self_tail: None,
            expression_types: HashMap::new(),
            named_place_roots: HashMap::new(),
            proof_nodes: CallableProofNodes {
                calls: Some(calls),
                ..Default::default()
            },
            scalar_self_tail_types: !calls.self_tail_candidates.is_empty()
                && super::super::reference::self_tail::scalar_body_types(calls),
            body: PhantomData,
        };
        let mut bind_type = |ordinal, expression| {
            if let Some(ty) = calls.structure.checked_types.expressions.get(&ordinal) {
                nodes
                    .expression_types
                    .insert(std::ptr::from_ref(expression), ty);
            }
        };
        let mut bind_call = |ordinal: OccurrenceOrdinal, expression: &'a ScalarExpression| {
            if matches!(expression, ScalarExpression::Member { .. }) {
                return Ok(());
            }
            let target = targets_by_ordinal.get(&ordinal).copied().ok_or_else(|| {
                let span = calls.occurrences[ordinal.0].span;
                format!(
                    "internal error: missing callable body call target in {source:?} at {}..{} (occurrence {})",
                    span.start, span.end, ordinal.0,
                )
            })?;
            let node = std::ptr::from_ref(expression);
            nodes.targets.insert(node, target);
            if let Some(proof) = checked_proof.filter(|proof| proof.recursive() == ordinal) {
                if matches!(expression, ScalarExpression::Call { .. }) {
                    nodes.checked_self_tail = Some((expression, proof));
                }
            }
            if calls
                .self_tail_candidates
                .binary_search_by_key(&ordinal.0, |candidate| candidate.0)
                .is_ok()
            {
                nodes.self_tail_candidates.insert(node, expression);
            }
            Ok(())
        };
        let mut bind_named_place = |ordinal, place: &'a ScalarPlace| {
            if let Some(root) = calls.prepared_named_place_root(ordinal) {
                nodes
                    .named_place_roots
                    .insert(std::ptr::from_ref(place), root);
            }
        };
        Binder {
            structure: &calls.structure,
            source,
            region: "callable body",
            bind_call: &mut bind_call,
            bind_type: (checked_proof.is_some() || !calls.self_tail_candidates.is_empty())
                .then_some(&mut bind_type as _),
            bind_named_place: Some(&mut bind_named_place),
            proof_nodes: Some(&mut nodes.proof_nodes),
        }
        .block_items(Parent::Block(calls.structure.root), body)?;
        if nodes.self_tail_candidates.len() != calls.self_tail_candidates.len() {
            return Err(format!(
                "internal error: self-tail candidates do not match canonical callable body in {source:?}"
            ));
        }
        Ok(nodes)
    }

    pub(crate) fn has_self_tail_candidates(&self) -> bool {
        !self.self_tail_candidates.is_empty()
    }

    pub(crate) fn has_scalar_self_tail_types(&self) -> bool {
        self.scalar_self_tail_types
    }

    pub(crate) fn has_checked_self_tail(&self) -> bool {
        self.checked_self_tail.is_some()
    }

    pub(crate) fn checked_primitive_outputs(
        &self,
        cfg: &ScalarReferenceCfg,
    ) -> Option<[CfgPointId; 2]> {
        self.checked_self_tail?.1.primitive_outputs(cfg)
    }

    pub(crate) fn is_self_tail_candidate(&self, expression: &ScalarExpression) -> bool {
        self.checked_self_tail
            .is_some_and(|(checked, _)| std::ptr::eq(checked, expression))
            || self
                .self_tail_candidates
                .contains_key(&std::ptr::from_ref(expression))
    }

    pub(crate) fn self_tail_candidates(&self) -> impl Iterator<Item = &'a ScalarExpression> + '_ {
        self.self_tail_candidates
            .values()
            .copied()
            .chain(self.checked_self_tail.map(|(node, _)| node))
    }

    pub(crate) fn lexical_constructions(&self) -> &[AuthoredLexicalOccurrence<'a>] {
        &self.proof_nodes.lexical_constructions
    }

    /// Look up the checked type of an exact expression in the bound body.
    /// Unlike the self-tail cache, this does not require a tail candidate.
    pub(crate) fn runtime_match_binding(&self) -> Option<usize> {
        self.proof_nodes.runtime_match_binding
    }

    pub(crate) fn canonical_expression_type(&self, expression: &ScalarExpression) -> Option<&'a ScalarType> {
        let ordinal = self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        self.proof_nodes.calls?.structure.checked_types.expressions.get(ordinal)
    }

    pub(crate) fn expression_type(&self, expression: &ScalarExpression) -> Option<&'a ScalarType> {
        self.expression_types
            .get(&std::ptr::from_ref(expression))
            .copied()
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) fn named_place_root(
        &self,
        place: &ScalarPlace,
    ) -> Option<&'a NamedPlaceRootIdentity> {
        self.named_place_roots
            .get(&std::ptr::from_ref(place))
            .copied()
    }

    pub(crate) fn target(
        &self,
        expression: &ScalarExpression,
    ) -> Result<&'a ResolvedCallTarget, String> {
        self.targets
            .get(&std::ptr::from_ref(expression))
            .copied()
            .ok_or_else(|| {
                let span = expression_span(expression);
                format!(
                    "internal error: missing canonical callable body call node in {:?} at {}..{}",
                    self.source, span.start, span.end,
                )
            })
    }
}

#[allow(dead_code)]
impl<'a> CallableBodyCallNodes<'a> {
    pub(crate) fn literal_field(
        &self,
        value: &ScalarExpression,
    ) -> Option<&'a ScalarStructFieldId> {
        let ordinal = self
            .proof_nodes
            .expressions
            .get(&std::ptr::from_ref(value))?;
        self.proof_nodes
            .calls?
            .structure
            .literal_fields
            .get(ordinal)
    }

    pub(crate) fn plain_name(&self, value: &ScalarExpression) -> Option<&'a PlainNameIdentity> {
        let ordinal = *self
            .proof_nodes
            .expressions
            .get(&std::ptr::from_ref(value))?;
        self.proof_nodes.calls?.prepared_plain_name(ordinal)
    }

    pub(crate) fn qualified_callable_value(&self, value: &ScalarExpression) -> Option<&'a SourceSpan> {
        let ordinal = *self.proof_nodes.expressions.get(&std::ptr::from_ref(value))?;
        self.proof_nodes.calls?.prepared_qualified_callable(ordinal)
    }

    pub(crate) fn lexical_member(
        &self,
        value: &ScalarExpression,
    ) -> Option<(
        &'a crate::scalar::ReferenceBindingId,
        &'a ScalarStructFieldId,
    )> {
        if !matches!(value, ScalarExpression::Member { .. }) {
            return None;
        }
        let ordinal = *self
            .proof_nodes
            .expressions
            .get(&std::ptr::from_ref(value))?;
        self.proof_nodes.calls?.prepared_lexical_member(ordinal)
    }

    pub(crate) fn direct_destination(
        &self,
        place: &ScalarPlace,
    ) -> Option<&'a DirectDestinationIdentity> {
        let ordinal = *self.proof_nodes.places.get(&std::ptr::from_ref(place))?;
        self.proof_nodes.calls?.prepared_direct_destination(ordinal)
    }

    pub(crate) fn checked_branch_outputs(&self, expression: &ScalarExpression) -> Option<&'a [ScalarType]> {
        let ordinal = self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        self.proof_nodes.calls?.structure.conditional_output_projections.get(ordinal)
            .map(|row| row.types.as_slice())
    }

    pub(crate) fn checked_expression_type(
        &self,
        value: &ScalarExpression,
    ) -> Option<&'a ScalarType> {
        let ordinal = self
            .proof_nodes
            .expressions
            .get(&std::ptr::from_ref(value))?;
        self.proof_nodes
            .calls?
            .structure
            .checked_types
            .expressions
            .get(ordinal)
    }

    pub(crate) fn checked_value_field(
        &self,
        expression: &ScalarExpression,
    ) -> Option<&'a crate::ScalarStructFieldId> {
        let ordinal = self.proof_nodes.expressions.get(&std::ptr::from_ref(expression))?;
        self.proof_nodes.calls?.structure.value_fields.get(ordinal)
    }

    pub(crate) fn checked_place_type(&self, place: &ScalarPlace) -> Option<&'a ScalarType> {
        let ordinal = self.proof_nodes.places.get(&std::ptr::from_ref(place))?;
        self.proof_nodes
            .calls?
            .structure
            .checked_types
            .places
            .get(ordinal)
    }

    pub(crate) fn module_address_declaration(&self, place: &ScalarPlace) -> Option<&'a SourceSpan> {
        let ordinal = *self.proof_nodes.places.get(&std::ptr::from_ref(place))?;
        self.proof_nodes.calls?.structure.module_address_declaration(ordinal)
    }

    pub(crate) fn is_module_array_replacement_place(&self, place: &ScalarPlace) -> bool {
        let Some(ordinal) = self.proof_nodes.places.get(&std::ptr::from_ref(place)) else { return false; };
        self.proof_nodes.calls.is_some_and(|calls| {
            crate::scalar::reference::module_callable_replacement_places(calls, self.source)
                .values().any(|candidate| candidate == ordinal)
        })
    }

    pub(crate) fn final_output(&self, value: &ScalarExpression) -> Option<usize> {
        self.proof_nodes
            .final_outputs
            .get(&std::ptr::from_ref(value))
            .copied()
    }

    pub(crate) fn evaluation_point(
        &self,
        facts: &CallablePointFacts,
        value: &ScalarExpression,
    ) -> Option<CfgPointId> {
        let ordinal = self
            .proof_nodes
            .expressions
            .get(&std::ptr::from_ref(value))?;
        facts.evaluations.get(ordinal).copied()
    }

    pub(crate) fn frozen_install(
        &self,
        facts: &CallablePointFacts,
        place: &ScalarPlace,
    ) -> Option<FrozenInstall> {
        let ordinal = self.proof_nodes.places.get(&std::ptr::from_ref(place))?;
        facts.installs.get(ordinal).copied()
    }

    pub(crate) fn binding_definition(
        &self,
        facts: &CallablePointFacts,
        binding: &ScalarBinding,
        receiver: usize,
    ) -> Option<BindingDefinition> {
        let position = self
            .proof_nodes
            .bindings
            .get(&std::ptr::from_ref(binding))?;
        facts
            .definitions
            .get(&(position.block, position.item, receiver))
            .copied()
    }

    pub(crate) fn formal<'facts>(
        &self,
        facts: &'facts CallablePointFacts,
        parameter: usize,
    ) -> Option<(&'facts crate::scalar::ReferenceBindingId, &'a ScalarType)> {
        let slot = self.proof_nodes.calls?.boundary.parameters.get(parameter)?;
        if slot.ordinal != parameter {
            return None;
        }
        Some((facts.formals.get(&parameter)?, &slot.ty))
    }
}

struct Binder<'a, 'bind> {
    structure: &'a OccurrenceStructure,
    source: &'a SourceIdentity,
    region: &'static str,
    bind_call: &'bind mut dyn FnMut(OccurrenceOrdinal, &'a ScalarExpression) -> Result<(), String>,
    bind_type: Option<&'bind mut dyn FnMut(OccurrenceOrdinal, &'a ScalarExpression)>,
    bind_named_place: Option<&'bind mut dyn FnMut(OccurrenceOrdinal, &'a ScalarPlace)>,
    proof_nodes: Option<&'bind mut CallableProofNodes<'a>>,
}

impl<'a> Binder<'a, '_> {
    fn initializer_items(
        &mut self,
        region: &ModuleInitializationRegion,
        items: &'a [ScalarItem],
    ) -> Result<(), String> {
        let root = Parent::Block(self.structure.root);
        for step in &region.steps {
            match (&step.kind, &items[step.item]) {
                (
                    ModuleInitializationStepKind::NamespaceDispatch { .. },
                    ScalarItem::Namespace(_),
                ) => {}
                (
                    ModuleInitializationStepKind::BindingInitialization,
                    ScalarItem::Binding(binding),
                ) => self.binding(root, step.item, binding)?,
                (ModuleInitializationStepKind::ExecutableItem, ScalarItem::Executable(item)) => {
                    self.item(root, step.item, item, ScalarBlockItemRole::Ordinary)?
                }
                _ => unreachable!("initializer dispatch derives from the exact item slice"),
            }
        }
        Ok(())
    }

    fn invalid_edge(&self, parent: Parent, edge: Edge) -> String {
        format!(
            "internal error: invalid {} structural edge {parent:?}/{edge:?} in {:?}",
            self.region, self.source,
        )
    }

    fn expression(
        &mut self,
        parent: Parent,
        edge: Edge,
        expression: &'a ScalarExpression,
    ) -> Result<(), String> {
        let Some(&Node::Expression(ordinal)) = self.structure.edges.get(&(parent, edge)) else {
            return Err(self.invalid_edge(parent, edge));
        };
        if let Some(nodes) = &mut self.proof_nodes {
            nodes
                .expressions
                .insert(std::ptr::from_ref(expression), ordinal);
            if parent == Parent::Block(self.structure.root) {
                if let Edge::FinalOutput { output, .. } = edge {
                    nodes
                        .final_outputs
                        .insert(std::ptr::from_ref(expression), output);
                }
            }
        }
        if let Some(bind_type) = &mut self.bind_type {
            bind_type(ordinal, expression);
        }
        let parent = Parent::Expression(ordinal);
        match expression {
            // The child body has its own occurrence inventory. This walker is
            // inspecting the parent's descriptor construction occurrence.
            ScalarExpression::CallableLiteral(literal) => {
                if let Some(nodes) = &mut self.proof_nodes {
                    if nodes.tracks_lexical_constructions() {
                        let signature = self.structure.checked_types.expressions.get(&ordinal)
                            .filter(|ty| matches!(ty, ScalarType::Callable { .. }))
                            .ok_or_else(|| "missing checked lexical literal signature".to_owned())?;
                        let child = nodes.lexical_child(literal.span)
                            .and_then(|calls| calls.lexical_capture_cells(&literal.body));
                        if child.is_none() {
                            return Err("literal differs from its checked lexical body receipt".into());
                        }
                        nodes.lexical_constructions.push(AuthoredLexicalOccurrence::Literal(literal, signature));
                    }
                }
            }
            ScalarExpression::Match { scrutinee, arms, .. } => {
                self.expression(parent, Edge::MatchScrutinee, scrutinee)?;
                for (index, arm) in arms.iter().enumerate() {
                    self.block(parent, Edge::MatchArm(index), &arm.body)?;
                }
            }
            ScalarExpression::EnumConstructor { arguments, .. } => {
                for (index, argument) in arguments.iter().enumerate() {
                    self.expression(parent, Edge::AggregateElement(index), argument)?;
                }
            }
            ScalarExpression::Assignment(assignment) => {
                for (output, value) in assignment.rhs().evaluations() {
                    self.expression(parent, Edge::AssignmentExpressionRhs(output), value)?;
                }
                for (position, target) in assignment.targets.iter().enumerate() {
                    self.place(parent, Edge::AssignmentExpressionDestination(position), &target.place)?;
                }
            }
            ScalarExpression::RuntimeMatch(_) => {},
            ScalarExpression::Contextual { .. } => {}
            ScalarExpression::AnonymousCallable { .. } => {}
            ScalarExpression::IndexedInvoke { selected, arguments, .. } => {
                if let Some(nodes) = &mut self.proof_nodes {
                    if let ScalarExpression::IndexedRead { place: ScalarPlace::Index { base, .. }, .. } = selected.as_ref() {
                        if matches!(base.as_ref(), ScalarPlace::Name { .. }) {
                            nodes.indexed_callable_roots.insert(std::ptr::from_ref(base.as_ref()));
                        }
                    }
                }
                self.expression(parent, Edge::CallableSelection, selected)?;
                for (index, argument) in arguments.iter().enumerate() {
                    self.expression(parent, Edge::CallArgument(index), argument)?;
                }
            }
            ScalarExpression::Call { arguments, .. } => {
                (self.bind_call)(ordinal, expression)?;
                for (index, argument) in arguments.iter().enumerate() {
                    self.expression(parent, Edge::CallArgument(index), argument)?;
                }
            }
            ScalarExpression::Binary { left, right, .. } => {
                self.expression(parent, Edge::BinaryLeft, left)?;
                self.expression(parent, Edge::BinaryRight, right)?;
            }
            ScalarExpression::Unary { operand, .. } => {
                self.expression(parent, Edge::UnaryOperand, operand)?;
            }
            ScalarExpression::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                self.expression(parent, Edge::Condition, condition)?;
                self.block(parent, Edge::ThenBranch, then_branch)?;
                self.block(parent, Edge::ElseBranch, else_branch)?;
            }
            ScalarExpression::UnitIf {
                condition,
                then_branch,
                ..
            } => {
                self.expression(parent, Edge::Condition, condition)?;
                self.block(parent, Edge::ThenBranch, then_branch)?;
            }
            ScalarExpression::Block(block) => self.block(parent, Edge::BlockBody, block)?,
            ScalarExpression::ValueField { receiver, indices, .. } => {
                self.expression(parent, Edge::ValueFieldReceiver, receiver)?;
                for (i, index) in indices.iter().enumerate() {
                    self.expression(parent, Edge::ValueFieldIndex(i), index)?;
                }
            }
            ScalarExpression::RawAddress { place, .. }
            | ScalarExpression::CheckedAddress { place, .. }
            | ScalarExpression::Dereference { place, .. }
            | ScalarExpression::IndexedRead { place, .. } => {
                self.place(parent, Edge::ExpressionPlace, place)?;
            }
            ScalarExpression::StructLiteral { fields, .. } => {
                for (index, field) in fields.iter().enumerate() {
                    if let Some(allocator) = &field.allocator {
                        self.expression(parent, Edge::AggregateFieldAllocator(index), allocator)?;
                    }
                    self.expression(parent, Edge::AggregateField(index), &field.value)?;
                }
            }
            ScalarExpression::GeneratedArray { factory, count, .. } => {
                self.expression(parent, Edge::GeneratedArrayFactory, factory)?;
                self.expression(parent, Edge::GeneratedArrayExtent, count)?;
            }
            ScalarExpression::IndexedCall { place, arguments, .. } => {
                self.place(parent, Edge::IndexedCallablePlace, place)?;
                for (position, argument) in arguments.iter().enumerate() {
                    self.expression(parent, Edge::CallArgument(position), argument)?;
                }
            }
            ScalarExpression::ArrayLiteral { elements, .. } => {
                for (index, element) in elements.iter().enumerate() {
                    self.expression(parent, Edge::AggregateElement(index), element)?;
                }
            }
            ScalarExpression::Member { .. } => (self.bind_call)(ordinal, expression)?,
            ScalarExpression::Name { .. }
            | ScalarExpression::Integer { .. }
            | ScalarExpression::InvalidInteger { .. }
            | ScalarExpression::Float { .. }
            | ScalarExpression::InvalidFloat { .. }
            | ScalarExpression::Boolean { .. }
            | ScalarExpression::Char { .. }
            | ScalarExpression::Utf8 { .. } => {}
        }
        Ok(())
    }

    fn place(&mut self, parent: Parent, edge: Edge, place: &'a ScalarPlace) -> Result<(), String> {
        let Some(&Node::Place(ordinal)) = self.structure.edges.get(&(parent, edge)) else {
            return Err(self.invalid_edge(parent, edge));
        };
        if let Some(nodes) = &mut self.proof_nodes {
            nodes.places.insert(std::ptr::from_ref(place), ordinal);
        }
        let parent = Parent::Place(ordinal);
        match place {
            ScalarPlace::Contextual { .. } => Ok(()),
            ScalarPlace::Name { .. } => {
                if let Some(bind_named_place) = &mut self.bind_named_place {
                    bind_named_place(ordinal, place);
                }
                Ok(())
            }
            ScalarPlace::Field { base, .. } => self.place(parent, Edge::PlaceBase, base),
            ScalarPlace::Index { base, index, .. } => {
                self.place(parent, Edge::PlaceBase, base)?;
                self.expression(parent, Edge::PlaceIndex, index)
            }
            ScalarPlace::Dereference { pointer, .. } => {
                self.expression(parent, Edge::DereferencePointer, pointer)
            }
        }
    }

    fn block(&mut self, parent: Parent, edge: Edge, block: &'a ScalarBlock) -> Result<(), String> {
        let Some(&Node::Block(ordinal)) = self.structure.edges.get(&(parent, edge)) else {
            return Err(self.invalid_edge(parent, edge));
        };
        self.block_items(Parent::Block(ordinal), block)
    }

    fn block_items(&mut self, parent: Parent, block: &'a ScalarBlock) -> Result<(), String> {
        if let (Some(nodes), Parent::Block(ordinal)) = (&mut self.proof_nodes, parent) {
            nodes.blocks.insert(std::ptr::from_ref(block), ordinal);
        }
        for (index, (item, role)) in block.items_with_output_roles().enumerate() {
            let ordinary = matches!(role, ScalarBlockItemRole::Ordinary);
            self.item(parent, index, item, role)?;
            let ScalarBlockItem::Assignment(statement) = item else { continue; };
            let ([destination], [rhs]) = (statement.targets.as_slice(), statement.values.as_slice()) else { continue; };
            let ScalarPlace::Index { base, .. } = &destination.place else { continue; };
            if !matches!(base.as_ref(), ScalarPlace::Name { .. })
                || !ordinary || block.terminated_items.get(index) != Some(&true)
            { continue; }
            let (Some(nodes), Parent::Block(ordinal)) = (&mut self.proof_nodes, parent) else { continue; };
            let Some(calls) = nodes.calls else { continue; };
            let Some(group) = calls.assignments.get(&(ordinal, index)) else { continue; };
            let slots = group.destinations().as_slice();
            let inputs = group.rhs_evaluations().as_slice();
            if matches!((slots, inputs), ([slot], [input])
                if slot.position == 0 && input.position == 0
                    && nodes.places.get(&std::ptr::from_ref(&destination.place)) == Some(&slot.destination)
                    && nodes.expressions.get(&std::ptr::from_ref(rhs)) == Some(&input.expression)
                    && matches!(&slot.replacement, AssignmentReplacement::Resolved(ScalarType::Callable { .. }))
                    && !calls.structure.resolved_namespace_places.contains_key(&slot.destination))
                && group.projected_outputs().len() == 0
            {
                nodes.callable_array_statements.insert(std::ptr::from_ref(statement));
            }
        }
        Ok(())
    }

    fn binding(
        &mut self,
        parent: Parent,
        item: usize,
        binding: &'a ScalarBinding,
    ) -> Result<(), String> {
        if let (Some(nodes), Parent::Block(block)) = (&mut self.proof_nodes, parent) {
            if nodes.calls.is_some() && block == self.structure.root
                && matches!(&binding.value, ScalarExpression::RuntimeMatch(_))
                && nodes.runtime_match_binding.replace(item).is_some()
            {
                return Err("multiple runtime match initializers in one source block are not supported".to_owned());
            }
            if nodes.initializer_bindings {
                if binding.is_allocation {
                    nodes.initializer_allocations.push(binding);
                } else if matches!(&binding.value, ScalarExpression::CheckedAddress {
                    mutability: crate::scalar::ScalarReferenceMutability::Shared,
                    place: ScalarPlace::Index { base, .. }, ..
                } if matches!(base.as_ref(), ScalarPlace::Name { .. }))
                    && binding.fallible_assignment.is_none()
                    && matches!(binding.output_origin, ScalarBindingOutputOrigin::SingleExpression)
                {
                    nodes.initializer_shared_holders.push(binding);
                }
            }
            if nodes.calls.is_some() || nodes.initializer_bindings {
                nodes
                    .bindings
                    .insert(std::ptr::from_ref(binding), BlockPosition { block, item });
            }
        }
        for (position, receiver) in binding.receivers.iter().enumerate() {
            if let Some(allocator) = &receiver.allocator {
                self.expression(parent, Edge::BindingAllocator { item, position }, allocator)?;
            }
        }
        if binding.is_allocation {
            for (position, receiver) in binding.receivers.iter().enumerate() {
                if let Some(length) = &receiver.allocation_length {
                    self.expression(
                        parent,
                        Edge::BindingAllocationLength { item, position },
                        length,
                    )?;
                }
            }
        } else {
            let outputs = match binding.output_origin {
                ScalarBindingOutputOrigin::SingleExpression => 1,
                ScalarBindingOutputOrigin::IndependentExpressions => {
                    binding.output_values.len().max(1)
                }
            };
            for output in 0..outputs {
                let ScalarBindingOutput::Evaluate(value) = binding.output_source(output) else {
                    unreachable!("initializer binding outputs share the primary expression");
                };
                self.expression(parent, Edge::BindingRoot { item, output }, value)?;
            }
        }
        Ok(())
    }

    fn item(
        &mut self,
        parent: Parent,
        item: usize,
        statement: &'a ScalarBlockItem,
        role: ScalarBlockItemRole<'_>,
    ) -> Result<(), String> {
        match statement {
            ScalarBlockItem::LocalFunction(function) => {
                if let Some(nodes) = &mut self.proof_nodes {
                    if nodes.tracks_lexical_constructions() {
                        let Parent::Block(ordinal) = parent else {
                            return Err("lexical declaration does not belong to a block".into());
                        };
                        let row = self.structure.blocks.get(ordinal.0)
                            .and_then(|region| region.items.iter().find(|row| row.position == item));
                        if !matches!(row, Some(row)
                            if row.position == item && matches!(&row.kind,
                                BlockItemKind::ClosureConstruction { span } if *span == function.span))
                        {
                            return Err("lexical declaration differs from its checked block occurrence".into());
                        }
                        let child = nodes.lexical_child(function.span)
                            .and_then(|calls| calls.lexical_capture_cells(&function.body));
                        if child.is_none() {
                            return Err("declaration differs from its checked lexical body receipt".into());
                        }
                        nodes.lexical_constructions.push(AuthoredLexicalOccurrence::Declaration(function));
                    }
                }
                Ok(())
            }
            ScalarBlockItem::LocalBinding(binding) => self.binding(parent, item, binding),
            ScalarBlockItem::Expression(expression) => {
                let edge = match role {
                    ScalarBlockItemRole::Ordinary => Edge::ExpressionItem { item },
                    ScalarBlockItemRole::FinalOutput { output, .. } => {
                        Edge::FinalOutput { item, output }
                    }
                };
                self.expression(parent, edge, expression)
            }
            ScalarBlockItem::Assignment(assignment) => {
                for (output, value) in assignment.rhs().evaluations() {
                    self.expression(parent, Edge::AssignmentRhs { item, output }, value)?;
                }
                for (destination, target) in assignment.targets.iter().enumerate() {
                    self.place(
                        parent,
                        Edge::AssignmentDestination { item, destination },
                        &target.place,
                    )?;
                }
                Ok(())
            }
        }
    }
}

#[cfg(test)]
mod tests;
