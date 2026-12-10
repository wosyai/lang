//! Relocate only untyped declarations from a copied canonical CST subtree.
//! Prepared identities, resolved places, ownership and CFG are not moved.
use super::*;

pub fn relocate_scalar_item(mut item: ScalarItem, old_base: u32, new_base: u32) -> Option<ScalarItem> {
    item.relocate(i64::from(new_base) - i64::from(old_base))?;
    Some(item)
}

trait Relocate {
    fn relocate(&mut self, delta: i64) -> Option<()>;
}

impl Relocate for ByteSpan {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        self.start = u32::try_from(i64::from(self.start) + delta).ok()?;
        self.end = u32::try_from(i64::from(self.end) + delta).ok()?;
        Some(())
    }
}

impl<T: Relocate> Relocate for Vec<T> {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        self.iter_mut().try_for_each(|entry| entry.relocate(delta))
    }
}

impl<T: Relocate> Relocate for Option<T> {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        match self { Some(value) => value.relocate(delta), None => Some(()) }
    }
}

impl<T: Relocate> Relocate for Box<T> {
    fn relocate(&mut self, delta: i64) -> Option<()> { self.as_mut().relocate(delta) }
}

impl Relocate for (String, ByteSpan) {
    fn relocate(&mut self, delta: i64) -> Option<()> { self.1.relocate(delta) }
}

macro_rules! fields {
    ($delta:expr; $($field:expr),+ $(,)?) => {{ $($field.relocate($delta)?;)+ Some(()) }};
}

macro_rules! struct_fields {
    ($ty:ty; $($field:ident),+ $(,)?) => {
        impl Relocate for $ty {
            fn relocate(&mut self, delta: i64) -> Option<()> { fields!(delta; $(self.$field),+) }
        }
    };
}

struct_fields!(ScalarOutput; ty, span);
struct_fields!(ScalarOutputSequence; outputs, span);
struct_fields!(ScalarOutputReceiver; name_span, ty, allocation_length, allocator, span);
struct_fields!(ScalarOutputValue; ty, span, value);
struct_fields!(ScalarStructLiteralField; name_span, allocator, value, span);
struct_fields!(ScalarTypeArgument; ty, span);
struct_fields!(ScalarAssignmentCompound; span);
struct_fields!(ScalarAssignmentTarget; receiver_span, target_span, span, place);
struct_fields!(ScalarAssignment; compound, receiver_span, target_span, targets, value, values, span);
struct_fields!(ScalarBinding; name_span, declared_type, value, receivers, output_sequence, output_values, fallible_allocation_span, span);
struct_fields!(ScalarNamespace; binding_span, package_span, path_span, span);
struct_fields!(ScalarCallableLiteral; parameter_spans, body, span);
struct_fields!(ScalarGenericParameter; span);
struct_fields!(ScalarExternFunction; signature, name_span, signature_span, span);
struct_fields!(ScalarExtern; actual_module, functions, binding_span, module_span, span);
struct_fields!(ScalarComptimeSite; identifier_span, span);
struct_fields!(ScalarBlock; items, final_output_values, span, compile_time);
struct_fields!(ScalarMatchArm; variant_span, bindings, payload_types, body);

impl Relocate for ScalarType {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        use ScalarType::*;
        match self {
            Unit | Bool | I8 | I16 | I32 | I64 | I128 | U8 | U16 | U32 | U64 | U128 | F32 | F64
            | Char | ArtifactId | StorageRegion | Error => Some(()),
            RawPointer(inner) | CheckedReference { inner, .. } => inner.relocate(delta),
            Callable { outputs, parameters } => fields!(delta; outputs, parameters),
            Named { span, .. } => span.relocate(delta),
            Qualified { receiver_span, member_span, span, .. } => fields!(delta; receiver_span, member_span, span),
            Array { element, length_span, span, .. } => fields!(delta; element, length_span, span),
            RuntimeArray { element, span } => fields!(delta; element, span),
            Struct(_) | Enum(_) => None,
        }
    }
}

impl Relocate for ScalarFieldReference {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        match self { Self::Unresolved { span, .. } => span.relocate(delta), Self::Resolved(_) => None }
    }
}

impl Relocate for ScalarPlace {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        match self {
            Self::Name { span, .. } => span.relocate(delta),
            Self::Field { base, field, span } => fields!(delta; base, field, span),
            Self::Dereference { pointer, span, .. } => fields!(delta; pointer, span),
            Self::Index { base, index, span, index_span } => fields!(delta; base, index, span, index_span),
        }
    }
}

impl Relocate for ScalarExpression {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        use ScalarExpression::*;
        match self {
            Name { span, .. } | Integer { span, .. } | Float { span, .. } | InvalidFloat { span }
            | Boolean { span, .. } | Char { span, .. } | Utf8 { span, .. } => span.relocate(delta),
            InvalidInteger { span, error_span } => fields!(delta; span, error_span),
            Assignment(assignment) => assignment.relocate(delta),
            Match { scrutinee, arms, scrutinee_type, span } => fields!(delta; scrutinee, arms, scrutinee_type, span),
            EnumConstructor { arguments, resolved, span, .. } => {
                if resolved.is_some() { return None; }
                fields!(delta; arguments, span)
            }
            Member { enum_tag, receiver_span, name_span, span, .. } => {
                if enum_tag.is_some() { return None; }
                fields!(delta; receiver_span, name_span, span)
            }
            ValueField { receiver, indices, name_span, span, .. } => fields!(delta; receiver, indices, name_span, span),
            RawAddress { place, span } | CheckedAddress { place, span, .. } | Dereference { place, span }
            | IndexedRead { place, span } => fields!(delta; place, span),
            StructLiteral { fields, span } => fields!(delta; fields, span),
            ArrayLiteral { elements, span } => fields!(delta; elements, span),
            GeneratedArray { factory, count, span } => fields!(delta; factory, count, span),
            IndexedCall { place, arguments, span } => fields!(delta; place, arguments, span),
            Binary { left, right, span, .. } => fields!(delta; left, right, span),
            Unary { operand, span, .. } => fields!(delta; operand, span),
            Call { receiver_span, name_span, type_arguments, arguments, overload_selection, span, .. } => {
                if overload_selection.is_some() { return None; }
                fields!(delta; receiver_span, name_span, type_arguments, arguments, span)
            }
            If { condition, then_branch, else_branch, span } => fields!(delta; condition, then_branch, else_branch, span),
            UnitIf { condition, then_branch, span } => fields!(delta; condition, then_branch, span),
            Block(block) => block.relocate(delta),
            CallableLiteral(literal) => literal.relocate(delta),
        }
    }
}

impl Relocate for ScalarExternModule {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        match self { Self::Valid(_) => Some(()), Self::Invalid { span, error_span } => fields!(delta; span, error_span) }
    }
}

impl Relocate for ScalarFunction {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        let ScalarReferenceCfg {
            facts, points, initial_points, allocations, array_receiver_release_candidates,
            nominal_qualified_owners, kinded_region_plan, regional_receiving_pairs,
            regional_borrowed_pairs, regional_return_pairs, regional_borrowed_returns,
            unwritten_raw_bindings, fallible_array_declarations, fallible_array_guards,
            specialized_policies, primary_call_points, indirect_checked_returns,
        } = &self.reference_cfg;
        if ![
            facts.is_empty(), points.is_empty(), initial_points.is_empty(), allocations.is_empty(),
            array_receiver_release_candidates.is_empty(), nominal_qualified_owners.is_empty(),
            kinded_region_plan.is_none(), regional_receiving_pairs.is_empty(),
            regional_borrowed_pairs.is_empty(), regional_return_pairs.is_empty(),
            regional_borrowed_returns.is_empty(), unwritten_raw_bindings.is_empty(),
            fallible_array_declarations.is_empty(), fallible_array_guards.is_empty(),
            specialized_policies.is_empty(), primary_call_points.is_empty(), indirect_checked_returns.is_empty(),
        ].into_iter().all(|empty| empty) {
            return None;
        }
        fields!(delta; self.name_span, self.signature, self.parameter_spans, self.body, self.span,
            self.generic_parameters, self.overload_arms)
    }
}

impl Relocate for ScalarBlockItem {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        match self {
            Self::LocalBinding(value) => value.relocate(delta),
            Self::Expression(value) => value.relocate(delta),
            Self::Assignment(value) => value.relocate(delta),
            Self::LocalFunction(value) => value.relocate(delta),
        }
    }
}

impl Relocate for ScalarItem {
    fn relocate(&mut self, delta: i64) -> Option<()> {
        match self {
            Self::Namespace(value) => value.relocate(delta),
            Self::Extern(value) => value.relocate(delta),
            Self::Binding(value) => value.relocate(delta),
            Self::Function(value) => value.relocate(delta),
            Self::Executable(value) => value.relocate(delta),
        }
    }
}
