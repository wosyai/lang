//! Raw allocation identity and byte ranges. Allocation choices and writes
//! occur in the uninterrupted interpreter, not in proof observations.

use super::{CellState, Condition, EvaluationIds, Memory,
    PathCondition, PreparedExecution, RawByteAddress, Relation, SymbolicPlace, SymbolicRecord, Term, Value};
use super::super::{CoreOperationId as Core, ScalarByteOrder, ScalarLayout, SemanticExecutionAddress as Root,
    ScalarTargetLayout, SemanticDefinition, SemanticLayout, SemanticLookup, SemanticNominalId, SemanticNominalKind,
    SemanticPrimitive, SemanticType};
use std::{collections::{BTreeMap, BTreeSet}, sync::Arc};

#[derive(Clone, Debug)]
pub struct RawAllocation {
    extent: RawByteAddress,
    alignment: u64,
    target: ScalarTargetLayout,
    history: RawHistory,
}

#[derive(Clone, Debug, Default)]
struct RawHistory(Option<Arc<RawWrite>>);

#[derive(Debug)]
struct RawWrite {
    offset: RawByteAddress,
    content: RawWriteValue,
    prior: Option<Arc<RawWrite>>,
}

#[derive(Debug)]
enum RawWriteValue {
    Typed { ty: SemanticType, width: u64, value: Value },
    /// One initialization of the actual backing, retaining the factory's
    /// sparse/closed cell semantics rather than filling a dense vector.
    Generated { array: super::SparseArray, layout: ScalarLayout, end: RawByteAddress },
}

struct TypedRawWrite<'a> {
    offset: &'a RawByteAddress,
    ty: &'a SemanticType,
    width: u64,
    value: &'a Value,
}

impl RawWrite {
    fn typed(&self) -> Option<TypedRawWrite<'_>> {
        let RawWriteValue::Typed { ty, width, value } = &self.content else { return None; };
        Some(TypedRawWrite { offset: &self.offset, ty, width: *width, value })
    }
}

impl Drop for RawHistory {
    fn drop(&mut self) {
        let mut next = self.0.take();
        while let Some(write) = next.take() {
            if let Some(mut owned) = Arc::into_inner(write) { next = owned.prior.take(); }
        }
    }
}

impl RawAllocation {
    pub(super) fn target_layout(&self) -> ScalarTargetLayout { self.target }

    pub(super) fn allocate(extent: RawByteAddress, alignment: u64, target: ScalarTargetLayout) -> Self {
        Self { extent, alignment, target, history: RawHistory::default() }
    }

    pub(super) fn span(&self, path: &PathCondition, offset: &RawByteAddress, layout: &ScalarLayout) -> Option<Condition> {
        if self.alignment < layout.alignment || !offset.aligned(path, layout.alignment) { return None; }
        Some(Condition::And(
            Box::new(offset.compare(&RawByteAddress::zero(), path, Relation::Ge)?),
            Box::new(offset.translated(layout.size).compare(
                &self.extent, path, Relation::Le)?),
        ))
    }

    pub(super) fn backing_range(
        &self, path: &PathCondition, offset: &RawByteAddress, length: &Term, layout: &ScalarLayout,
    ) -> Option<Condition> {
        self.backing_range_for_value(path, offset, &Value::Integer(length.clone()), layout)
    }

    pub(super) fn backing_range_for_value(
        &self, path: &PathCondition, offset: &RawByteAddress, length: &Value, layout: &ScalarLayout,
    ) -> Option<Condition> {
        if self.alignment < layout.alignment || !offset.aligned(path, layout.alignment) { return None; }
        let end = offset.index(path, length, layout.size)?;
        Some(Condition::And(
            Box::new(offset.compare(&RawByteAddress::zero(), path, Relation::Ge)?),
            Box::new(end.compare(&self.extent, path, Relation::Le)?),
        ))
    }

    pub(super) fn written(
        &self, path: &PathCondition, offset: &RawByteAddress, ty: &SemanticType, layout: &ScalarLayout, value: &Value,
    ) -> Option<(Vec<(PathCondition, Self)>, Vec<PathCondition>)> {
        let inside = self.span(path, offset, layout)?;
        let store = Self {
            extent: self.extent.clone(), alignment: self.alignment, target: self.target,
            history: RawHistory(Some(Arc::new(RawWrite {
                offset: offset.clone(),
                content: RawWriteValue::Typed { ty: ty.clone(), width: layout.size, value: value.clone() },
                prior: self.history.0.clone(),
            }))),
        };
        Some((path.refine(&inside, true).into_iter().map(|path| (path, store.clone())).collect(),
            path.refine(&inside, false)))
    }

    pub(super) fn written_generated(
        &self, path: &PathCondition, offset: &RawByteAddress, layout: &ScalarLayout, array: &super::SparseArray,
    ) -> Option<Self> {
        let extent = array.extent.value();
        let contained = self.backing_range_for_value(path, offset, &extent, layout)?;
        if path.fact(&contained) != super::ConditionFact::AlwaysTrue { return None; }
        if layout.size == 0 || array.extent.against_constant(path, &num_bigint::BigInt::ZERO, Relation::Eq)
            .is_some_and(|condition| path.fact(&condition) == super::ConditionFact::AlwaysTrue)
        { return Some(self.clone()); }
        let end = offset.index(path, &extent, layout.size)?;
        Some(Self {
            extent: self.extent.clone(), alignment: self.alignment, target: self.target,
            history: RawHistory(Some(Arc::new(RawWrite {
                offset: offset.clone(),
                content: RawWriteValue::Generated { array: array.clone(), layout: layout.clone(), end },
                prior: self.history.0.clone(),
            }))),
        })
    }

    /// Recover a complete typed image with the exact newer element
    /// writes. This is shared by ordinary aggregate reads and reports.
    /// Ambiguous byte overlays remain to the normal per-lane decoder.
    pub(super) fn complete_typed_array_view(
        &self, path: &PathCondition, base: &RawByteAddress, extent: &super::ArrayIndex,
        element: &SemanticType, layout: &ScalarLayout,
    ) -> Option<Value> {
        use super::ConditionFact::AlwaysTrue;
        let end = base.index(path, &extent.value(), layout.size)?;
        let entails = |test: Option<Condition>| test.is_some_and(|test| path.fact(&test) == AlwaysTrue);
        let mut node = self.history.0.as_deref();
        let mut overlays = Vec::new();
        while let Some(write) = node {
            node = write.prior.as_deref();
            let write_end = match &write.content {
                RawWriteValue::Typed { width: 0, .. } => continue,
                RawWriteValue::Typed { width, .. } => write.offset.translated(*width),
                RawWriteValue::Generated { end, .. } => end.clone(),
            };
            if entails(write_end.compare(base, path, Relation::Le))
                || entails(end.compare(&write.offset, path, Relation::Le))
            { continue; }
            if let RawWriteValue::Typed { ty, width, value } = &write.content {
                if ty == element && *width == layout.size {
                    let index = write.offset.relative_element(base, path, layout.size)?;
                    if !entails(index.within_extent(path, extent)) { return None; }
                    overlays.push((index, value.clone()));
                    continue;
                }
                if let (SemanticType::Array { element: item, length }, Value::Array(array)) = (ty, value) {
                    if item.as_ref() == element && *width == layout.size.checked_mul(*length)?
                        && array.authored_length() == usize::try_from(*length).ok()?
                        && !(entails(write.offset.compare(base, path, Relation::Le))
                            && entails(end.compare(&write_end, path, Relation::Le)))
                    {
                        // A newer typed subarray replaces whole lanes, not the
                        // older image outside it. Visit only authored source
                        // lanes: the selected extent need not be enumerable.
                        let newer = overlays.len();
                        for source in 0..*length {
                            let address = write.offset.translated(layout.size.checked_mul(source)?);
                            let index = address.relative_element(base, path, layout.size)?;
                            match path.fact(&index.within_extent(path, extent)?) {
                                super::ConditionFact::AlwaysFalse => continue,
                                super::ConditionFact::BothPossible => return None,
                                AlwaysTrue => {}
                            }
                            let projected = array.project(path, &Term::constant(source));
                            if let Some(((_, first), rest)) = projected.values.split_first() {
                                if projected.outside.is_empty() && projected.unresolved.is_empty()
                                    && path.uncovered_by(projected.values.iter().map(|(row, _)| row)).is_empty()
                                    && rest.iter().all(|(_, value)| path.same_observed_value(first, value))
                                {
                                    overlays.push((index, first.clone()));
                                    continue;
                                }
                            }
                            // Only one newer whole element at this same view
                            // coordinate on the entire path can hide the lane.
                            // Other lanes of this donor are not newer writes.
                            if !overlays[..newer].iter().any(|(later, _)|
                                entails(index.condition(path, later, Relation::Eq))) { return None; }
                        }
                        continue;
                    }
                }
            }
            if !entails(end.compare(&write_end, path, Relation::Le)) { return None; }
            let same_start = entails(write.offset.compare(base, path, Relation::Eq));
            let apply = |mut array: super::SparseArray| {
                array.extent = extent.clone();
                for (index, value) in overlays.iter().rev() {
                    array.cells = array.cells.written(index.clone(), value.clone());
                }
                Value::SparseArray(array)
            };
            return match &write.content {
                RawWriteValue::Generated { array, layout: written, .. }
                    if &array.cells.element == element && written.size == layout.size
                        && written.alignment == layout.alignment =>
                {
                    // An interior view of a constant generator has the
                    // same baseline on its rebased coordinates. A source
                    // array with coordinate-dependent values, sparse
                    // writes, or arbitrary initial cells needs the
                    // original coordinate and cannot take this shortcut.
                    if !same_start && (!matches!(array.cells.generated_baseline(),
                        Some(super::cells::ArrayInitial::Constant(_)))
                        || array.cells.writes().next().is_some()
                        || !entails(write.offset.compare(base, path, Relation::Le))
                        || base.relative_element(&write.offset, path, layout.size).is_none())
                    { return None; }
                    Some(apply(array.clone()))
                }
                RawWriteValue::Typed { ty: SemanticType::Array { element: item, length }, width, value }
                    if item.as_ref() == element && *width == layout.size.checked_mul(*length)? =>
                {
                    match value {
                        Value::Array(array) if u64::try_from(array.authored_length()).ok()? == *length => {
                            let start = if same_start { 0 } else {
                                usize::try_from(base.relative_element(&write.offset, path, layout.size)?
                                    .singleton(path)?).ok()?
                            };
                            let count = usize::try_from(extent.singleton(path)?).ok()?;
                            let window = array.subview(path, start, count)?;
                            Some(Value::Array(overlays.into_iter().rev().fold(window,
                                |array, (index, value)| array.written(index, value))))
                        }
                        Value::SparseArray(array) if same_start && &array.cells.element == element
                            && array.extent.singleton(path)? == (*length).into() =>
                            Some(apply(array.clone())),
                        _ => None,
                    }
                }
                _ => None,
            };
        }
        None
    }

    /// Coordinates derivable from observed bytes, relative to one
    /// selected typed view. A coordinate is a candidate, not a write
    /// receipt or an assertion about the value currently inhabiting it.
    pub(super) fn report_cell_coordinates(
        &self, path: &PathCondition, base: &RawByteAddress, stride: u64,
    ) -> BTreeSet<super::ArrayIndex> {
        let mut indices = BTreeSet::new();
        if stride == 0 { return indices; }
        let stride_value = num_bigint::BigInt::from(stride);
        let mut node = self.history.0.as_deref();
        while let Some(entry) = node {
            node = entry.prior.as_deref();
            let Some(write) = entry.typed() else { continue; };
            if write.width == 0 { continue; }
            if let Some(index) = write.offset.relative_element(base, path, stride) {
                indices.insert(index);
            }
            // Narrow writes may be sub-byte-layout offsets inside an
            // element, rather than exact multiples of its stride.
            // Probe only the touched endpoints; larger regions are not
            // expanded into a list of unseen lanes.
            let offsets = write.offset.difference_bounds(base, path);
            let Some(begin) = offsets.low.filter(|value| Some(value) == offsets.high.as_ref()) else { continue; };
            let end = &begin + write.width - 1_u8;
            for byte in [begin, end] {
                let index = super::scaled_integer::floor_quotient(byte, &stride_value);
                if index >= num_bigint::BigInt::ZERO { indices.insert(Term::constant(index).into()); }
            }
        }
        indices
    }

    pub(super) fn read(
        &self, path: &PathCondition, offset: &RawByteAddress, ty: &SemanticType, layout: &ScalarLayout,
    ) -> Option<(Vec<(PathCondition, Value)>, Vec<PathCondition>)> {
        self.read_projected(path, offset, ty, layout, |_, _| None)
    }

    pub(super) fn read_in_context(
        &self, evaluator: &mut PreparedExecution<'_>,
        path: &PathCondition, offset: &RawByteAddress, ty: &SemanticType, layout: &ScalarLayout,
    ) -> Option<(Vec<(PathCondition, Value)>, Vec<PathCondition>)> {
        let (mut values, open) = self.read_projected(path, offset, ty, layout, |written, state| {
            if let Some(lanes) = project_stored_array_field(evaluator, self.target, written, offset, ty, layout, state) {
                return Some(lanes);
            }
            let bounds = offset.difference_bounds(written.offset, state);
            let displacement = bounds.low.filter(|first| Some(first) == bounds.high.as_ref())
                .and_then(|first| u64::try_from(first).ok())?;
            if displacement.checked_add(layout.size)? > written.width { return None; }
            project_stored_aggregate(evaluator, self.target, written, displacement, ty, layout.size, state)
                .map(|value| vec![(state.clone(), value)])
        })?;
        if open.is_empty() { return Some((values, open)); }
        if let SemanticType::Array { element, length } = ty {
            let mut unresolved = Vec::new();
            for path in open {
                if let Some(array) = self.read_array_with_overlays(&path, offset, layout, element, *length) {
                    values.push((path, array));
                } else {
                    unresolved.push(path);
                }
            }
            return Some((values, unresolved));
        }
        let SemanticType::Struct { module, name } = ty else { return Some((values, open)); };
        let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Struct };
        let Some(fields) = prepared_record_geometry(evaluator, self.target, &owner) else { return Some((values, open)); };
        let inside = self.span(path, offset, layout)?;
        let mut unresolved = Vec::new();
        for path in open {
            if path.fact(&inside) != super::ConditionFact::AlwaysTrue {
                unresolved.push(path);
                continue;
            }
            let mut rows = vec![(path, BTreeMap::new())];
            for (field, start, layout) in &fields {
                let mut next = Vec::new();
                let address = offset.translated(*start);
                for (path, mut observed) in rows {
                    let field_values = if field.ty == SemanticType::Primitive(SemanticPrimitive::Unit) && layout.size == 0 {
                        Some((vec![(path.clone(), Value::Unit)], Vec::new()))
                    } else {
                        // The field itself may be a value aggregate with a
                        // newer overlay on just one of its descendants. Use
                        // the same raw history at that field's prepared type
                        // and geometry; never make an independent value copy.
                        self.read_in_context(evaluator, &path, &address, &field.ty, layout)
                    };
                    let Some((mut read, open)) = field_values else { unresolved.push(path); continue; };
                    unresolved.extend(open);
                    if let Some((last, value)) = read.pop() {
                        for (path, value) in read {
                            let mut other = observed.clone();
                            other.insert(field.name.clone(), value);
                            next.push((path, other));
                        }
                        observed.insert(field.name.clone(), value);
                        next.push((last, observed));
                    }
                }
                rows = next;
                if rows.is_empty() { break; }
            }
            values.extend(rows.into_iter().map(|(path, fields)|
                (path, Value::Record(SymbolicRecord::ordinary(owner.clone(), fields)))));
        }
        Some((values, unresolved))
    }

    fn read_array_with_overlays(
        &self, path: &PathCondition, offset: &RawByteAddress, layout: &ScalarLayout,
        element: &SemanticType, length: u64,
    ) -> Option<Value> {
        use super::ConditionFact::AlwaysTrue;
        // Canonical fixed-array layout is the element's ABI size multiplied
        // by its declared extent, with no header or extra trailing padding.
        let stride = layout.size.checked_div(length)?;
        if stride == 0 || stride.checked_mul(length)? != layout.size
            || path.fact(&self.span(path, offset, layout)?) != AlwaysTrue
        { return None; }
        let element_layout = ScalarLayout { size: stride, alignment: layout.alignment };
        self.complete_typed_array_view(path, offset, &Term::constant(length).into(), element, &element_layout)
    }

    fn read_projected(
        &self, path: &PathCondition, offset: &RawByteAddress, ty: &SemanticType, layout: &ScalarLayout,
        mut project: impl FnMut(&TypedRawWrite<'_>, &PathCondition) -> Option<Vec<(PathCondition, Value)>>,
    ) -> Option<(Vec<(PathCondition, Value)>, Vec<PathCondition>)> {
        let inside = self.span(path, offset, layout)?;
        let mut remaining = path.refine(&inside, true);
        let mut open = path.refine(&inside, false);
        let mut partial = Vec::new();
        let mut exact = Vec::new();
        let mut node = self.history.0.as_deref();
        while let Some(write) = node {
            if remaining.is_empty() { break; }
            let mut older = Vec::new();
            for state in remaining {
                let Some(write) = write.typed() else {
                    let RawWriteValue::Generated { array, layout: stored_layout, end } = &write.content else { unreachable!() };
                    if &array.cells.element == ty && stored_layout == layout {
                        if let Some((index, inside)) = offset.relative_element(&write.offset, &state, layout.size)
                            .and_then(|index| {
                                let inside = index.within_extent(&state, &array.extent)?;
                                Some((index, inside))
                            })
                        {
                            older.extend(state.refine(&inside, false));
                            for admissible in state.refine(&inside, true) {
                                for (condition, content) in array.cells.read_index(&admissible, &index) {
                                    match content {
                                        super::CellContent::Known(value) => exact.push((condition, value)),
                                        super::CellContent::Unwritten { .. } | super::CellContent::Unresolved => open.push(condition),
                                    }
                                }
                            }
                            continue;
                        }
                    }
                    if let Some(disjoint) = generated_disjoint(&write.offset, end, offset, layout.size, &state) {
                        older.extend(state.refine(&disjoint, true));
                        open.extend(state.refine(&disjoint, false));
                    } else { open.push(state); }
                    continue;
                };
                if let Some(projected) = project_stored_array_element(&write, ty, layout, offset, &state) {
                    exact.extend(projected.values);
                    // These are whole element lanes on either side of the
                    // stored array, not partial overlaps of the same bytes.
                    older.extend(projected.outside);
                    continue;
                }
                if matches!(write.value, Value::Record(_) | Value::Array(_)) && write.width >= layout.size && write.ty != ty {
                    if let Some(rows) = project(&write, &state) {
                        exact.extend(rows);
                        continue;
                    }
                }
                let same = offset.compare(write.offset, &state, Relation::Eq);
                let unknown = if let Some(same) = same.filter(|_| write.width == layout.size) {
                    for path in state.refine(&same, true) {
                        if write.ty == ty {
                            exact.push((path, write.value.clone()));
                        } else if let Some(value) =
                            super::machine_scalar::bitcast_numeric(&path, write.ty, ty, write.value)
                        {
                            exact.push((path, value));
                        } else if matches!(write.ty, SemanticType::Array { element, .. }
                            if **element == SemanticType::Primitive(SemanticPrimitive::U8))
                            && super::machine_scalar::byte_width(ty).is_some() {
                            // A full-width byte-array store is also an image of
                            // this scalar. Decode it from the same write history.
                            partial.push(path);
                        } else {
                            open.push(path);
                        }
                    }
                    let different = state.refine(&same, false);
                    if layout.size != 0
                        && offset.aligned(&state, layout.size)
                        && write.offset.aligned(&state, layout.size)
                    {
                        // Distinct starts on this width's common byte grid
                        // cannot overlap. The two lanes need not have a fixed
                        // order on the path (e.g. adjacent periodic lanes).
                        older.extend(different);
                        Vec::new()
                    } else {
                        different
                    }
                } else { vec![state] };
                for state in unknown {
                    let before = offset.translated(layout.size).compare(write.offset, &state, Relation::Le);
                    let after = write.offset.translated(write.width).compare(offset, &state, Relation::Le);
                    if let (Some(before), Some(after)) = (before, after) {
                        let disjoint = Condition::Or(Box::new(before), Box::new(after));
                        older.extend(state.refine(&disjoint, true));
                        partial.extend(state.refine(&disjoint, false));
                    } else {
                        partial.push(state);
                    }
                }
            }
            remaining = older;
            node = write.prior.as_deref();
        }
        open.extend(remaining);
        for path in partial {
            if let Some(value) = self.compose_observed_bytes(&path, offset, ty, layout) {
                exact.push((path, value));
            } else {
                // An unwritten, ambiguous or invalid byte stays unresolved.
                open.push(path);
            }
        }
        Some((exact, open))
    }

    /// Reconstitute one scalar from the newest write to each byte. This
    /// bounded scratch is the largest scalar storage representation, not a
    /// cap on allocation length, history, or analysis paths.
    fn compose_observed_bytes(
        &self, path: &PathCondition, offset: &RawByteAddress, ty: &SemanticType, layout: &ScalarLayout,
    ) -> Option<Value> {
        let width = super::machine_scalar::byte_width(ty)?;
        if u64::try_from(width).ok()? != layout.size { return None; }
        let mut bytes = [0_u8; 16];
        let mut seen = [false; 16];
        let mut remaining = width;
        let mut history = self.history.0.as_deref();
        while let Some(write) = history {
            history = write.prior.as_deref();
            let Some(write) = write.typed() else {
                let RawWriteValue::Generated { end, .. } = &write.content else { unreachable!() };
                if generated_disjoint(&write.offset, end, offset, layout.size, path)
                    .is_some_and(|disjoint| path.fact(&disjoint) == super::ConditionFact::AlwaysTrue)
                { continue; }
                return None;
            };
            let bounds = write.offset.difference_bounds(offset, path);
            let (first, last) = (bounds.low?, bounds.high?);
            if first >= width.into() || last <= -num_bigint::BigInt::from(write.width) { continue; }
            if first != last { return None; }
            let start = i128::try_from(first).ok()?;
            let left = usize::try_from(start.max(0)).ok()?;
            let right = usize::try_from((start + i128::from(write.width)).min(width as i128)).ok()?;
            if seen[left..right].iter().all(|covered| *covered) { continue; }
            let scalar = match super::machine_scalar::byte_width(write.ty) {
                Some(width) if u64::try_from(width).ok()? == write.width =>
                    Some((width, super::machine_scalar::observed_bits(path, write.ty, write.value)?)),
                Some(_) => return None,
                None => None,
            };
            for target in left..right {
                if seen[target] { continue; }
                let writer = u64::try_from(target as i128 - start).ok()?;
                bytes[target] = if let Some((width, bits)) = scalar {
                    let writer = usize::try_from(writer).ok()?;
                    let shift = match self.target.byte_order {
                        ScalarByteOrder::Little => writer,
                        ScalarByteOrder::Big => width - writer - 1,
                    };
                    (bits >> (shift * 8)) as u8
                } else {
                    // Use the owning array's actual byte lane, including its
                    // value overlays. Never substitute an older byte for an
                    // unknown lane, or expand the whole array into storage.
                    let byte = SemanticType::Primitive(SemanticPrimitive::U8);
                    let layout = ScalarLayout { size: 1, alignment: 1 };
                    let lanes = project_stored_array_element(&write, &byte, &layout,
                        &write.offset.translated(writer), path)?;
                    if !lanes.outside.is_empty() || !lanes.unresolved.is_empty() { return None; }
                    let mut values = lanes.values.iter().map(|(lane, value)|
                        super::machine_scalar::observed_bits(lane, &byte, value).and_then(|n| u8::try_from(n).ok()));
                    let first = values.next()??;
                    if !values.all(|value| value == Some(first)) { return None; }
                    first
                };
                seen[target] = true;
                remaining -= 1;
            }
            if remaining == 0 {
                let bits = bytes[..width].iter().enumerate().fold(0_u128, |bits, (position, byte)| {
                    let shift = match self.target.byte_order {
                        ScalarByteOrder::Little => position,
                        ScalarByteOrder::Big => width - position - 1,
                    };
                    bits | (u128::from(*byte) << (shift * 8))
                });
                return super::machine_scalar::value_from_bits(ty, bits);
            }
        }
        None
    }
}

/// A live standard allocation cannot overlap another live standard allocation
/// or compiler-emitted static bytes. Require one byte strictly inside each
/// object; distinct literal occurrences alone do not rule out pooling.
pub(super) fn disjoint_live_addresses(
    path: &PathCondition, memory: &Memory<Value>, left: &Value, right: &Value,
) -> bool {
    let (Value::Place(left), Value::Place(right)) = (left, right) else { return false; };
    use SymbolicPlace::{Raw, StaticUtf8};
    match (left, right) {
        (Raw { allocation: a, .. }, Raw { allocation: b, .. }) if a != b => (),
        (Raw { .. }, StaticUtf8 { .. }) | (StaticUtf8 { .. }, Raw { .. }) => (),
        _ => return false,
    }
    let byte = ScalarLayout { size: 1, alignment: 1 };
    [left, right].into_iter().all(|place| {
        let inside = match place {
            Raw { allocation, offset } => match memory.observe(allocation).map(|cell| cell.state) {
                Some(CellState::Initialized(Value::RawAllocation(storage))) => storage.span(path, offset, &byte),
                _ => None,
            },
            StaticUtf8 { text, offset } => u64::try_from(text.len()).ok().and_then(|len| {
                let begin = offset.compare(&RawByteAddress::zero(), path, Relation::Ge)?;
                let end = offset.compare(&RawByteAddress::at(Term::constant(len)), path, Relation::Lt)?;
                Some(Condition::And(Box::new(begin), Box::new(end)))
            }),
            _ => None,
        };
        inside.is_some_and(|condition| path.fact(&condition) == super::ConditionFact::AlwaysTrue)
    })
}

/// A typed primitive may split the arriving path. Memory writes are
/// returned on only the paths on which the exact destination was observed.
#[derive(Default)]
pub(super) struct RawTransfer {
    pub values: Vec<(PathCondition, Value, Memory<Value>)>,
    pub open: Vec<PathCondition>,
}

pub(super) fn transfer(
    evaluator: &mut PreparedExecution<'_>, root: &Root, operation: Core, output: &SemanticType,
    type_arguments: &[SemanticType], arguments: &[Value], path: &PathCondition, memory: &Memory<Value>,
    ids: &mut EvaluationIds,
) -> Option<RawTransfer> {
    let open = || RawTransfer { open: vec![path.clone()], ..RawTransfer::default() };
    let current = |allocation| match memory.observe(allocation)?.state {
        CellState::Initialized(Value::RawAllocation(data)) => Some(data),
        _ => None,
    };
    Some(match (operation, arguments) {
        (Core::Alloc, [size, align, Value::GlobalRegion]) if size.is_integer() => {
            let SemanticLookup::Found(target) = evaluator.target_layout(root) else { return Some(open()); };
            let mut result = RawTransfer::default();
            // Invalid requests return null; valid requests can still fail
            // for capacity. The exact null continuation does not depend on
            // proving geometry for the distinct success alternative.
            result.values.push((path.clone(), Value::Null, memory.clone()));
            let extent = RawByteAddress::zero().index(path, size, 1);
            let AllocationRequests { valid, open } = classify_allocation_requests(path, extent.as_ref(), Some(size), align, target);
            result.open = open;
            for (path, alignment) in valid {
                // Only rows with authenticated allocator geometry are here.
                let extent = extent.as_ref().expect("classified extent");
                let mut next = memory.clone();
                let allocation = next.reserve(ids);
                let data = Value::RawAllocation(RawAllocation::allocate(extent.clone(), alignment, target));
                if next.write(ids, &allocation, data) {
                    result.values.push((path, Value::Place(SymbolicPlace::Raw {
                        allocation, offset: RawByteAddress::zero(),
                    }), next));
                } else {
                    result.open.push(path);
                }
            }
            result
        }
        (Core::Alloc, _) => open(),
        (Core::Load, [Value::Place(SymbolicPlace::StaticUtf8 { text, offset })])
            if *output == SemanticType::Primitive(SemanticPrimitive::U8) =>
        {
            let Some((values, pending)) = read_literal_bytes(text, offset, path) else { return Some(open()); };
            RawTransfer { values: values.into_iter().map(|(path, value)| (path, value, memory.clone())).collect(),
                open: pending }
        }
        (Core::Offset, [Value::Place(SymbolicPlace::StaticUtf8 { text, offset }), index])
            if type_arguments == [SemanticType::Primitive(SemanticPrimitive::U8)] =>
        {
            let Some(address) = offset.index(path, index, 1) else { return Some(open()); };
            let end = RawByteAddress::at(Term::constant(u64::try_from(text.len()).ok()?));
            let (Some(nonnegative), Some(within)) = (
                address.compare(&RawByteAddress::zero(), path, Relation::Ge),
                address.compare(&end, path, Relation::Le),
            ) else { return Some(open()); };
            let valid = Condition::And(Box::new(nonnegative), Box::new(within));
            let result = Value::Place(SymbolicPlace::StaticUtf8 { text: Arc::clone(text), offset: address });
            RawTransfer {
                values: path.refine(&valid, true).into_iter().map(|path| (path, result.clone(), memory.clone())).collect(),
                open: path.refine(&valid, false),
            }
        }
        (Core::Load, [Value::Place(SymbolicPlace::Raw { allocation, offset })]) => {
            let Some(data) = current(allocation) else { return Some(open()); };
            let SemanticLookup::Found(layout) = evaluator.type_layout(root, output) else { return Some(open()); };
            let Some((rows, open)) = data.read_in_context(evaluator, path, offset, output, &layout)
                else { return Some(open()); };
            RawTransfer { values: rows.into_iter().map(|(path, value)| (path, value, memory.clone())).collect(), open }
        }
        (Core::Store, [Value::Place(SymbolicPlace::Raw { allocation, offset }), value]) => {
            let (Some(data), [ty]) = (current(allocation), type_arguments) else { return Some(open()); };
            let SemanticLookup::Found(layout) = evaluator.type_layout(root, ty) else { return Some(open()); };
            let Some((rows, pending)) = data.written(path, offset, ty, &layout, value) else { return Some(open()); };
            let mut result = RawTransfer { open: pending, ..RawTransfer::default() };
            for (path, written) in rows {
                let mut next = memory.clone();
                if next.write(ids, allocation, Value::RawAllocation(written)) {
                    result.values.push((path, Value::Unit, next));
                } else {
                    result.open.push(path);
                }
            }
            result
        }
        (Core::Free, [Value::Null, Value::GlobalRegion]) =>
            RawTransfer { values: vec![(path.clone(), Value::Unit, memory.clone())], open: vec![] },
        (Core::Free, [pointer @ Value::OpaqueRawPointer(_), Value::GlobalRegion]) => {
            // The null portion is an exact no-op. Equality or nonnullness
            // is not proof that the remaining carrier owns any allocation.
            let Some(is_null) = path.observed_equality_condition(pointer, &Value::Null)
                else { return Some(open()); };
            RawTransfer {
                values: path.refine(&is_null, true).into_iter()
                    .map(|row| (row, Value::Unit, memory.clone())).collect(),
                open: path.refine(&is_null, false),
            }
        }
        (Core::Free, [Value::Place(SymbolicPlace::Raw { allocation, offset }), Value::GlobalRegion]) => {
            if current(allocation).is_none() { return Some(open()); }
            let Some(valid) = offset.compare(&RawByteAddress::zero(), path, Relation::Eq) else { return Some(open()); };
            let mut result = RawTransfer { open: path.refine(&valid, false), ..RawTransfer::default() };
            for path in path.refine(&valid, true) {
                let mut next = memory.clone();
                if next.release(ids, allocation) { result.values.push((path, Value::Unit, next)); }
                else { result.open.push(path); }
            }
            result
        }
        (Core::Offset, [Value::Place(SymbolicPlace::Raw { allocation, offset }), index]) => {
            let (Some(data), [element]) = (current(allocation), type_arguments) else { return Some(open()); };
            let SemanticLookup::Found(layout) = evaluator.type_layout(root, element) else { return Some(open()); };
            let Some(live_index) = encoded_offset(path, index, layout.size, data.target_layout())
                else { return Some(open()); };
            let Some(offset) = offset.index(path, index, layout.size) else { return Some(open()); };
            let (Some(nonnegative), Some(within_extent)) = (
                offset.compare(&RawByteAddress::zero(), path, Relation::Ge),
                offset.compare(&data.extent, path, Relation::Le),
            ) else { return Some(open()); };
            let spatial = Condition::And(Box::new(nonnegative), Box::new(within_extent));
            let valid = Condition::And(Box::new(live_index), Box::new(spatial));
            let pointer = Value::Place(SymbolicPlace::Raw { allocation: allocation.clone(), offset });
            RawTransfer {
                values: path.refine(&valid, true).into_iter().map(|path| (path, pointer.clone(), memory.clone())).collect(),
                open: path.refine(&valid, false),
            }
        }
        (Core::Offset, _) => open(),
        _ => return None,
    })
}

/// The supported default pointer geometries use one width for their
/// address and GEP index. Byte order affects memory overlays, not this
/// width; a prepared big-endian view may use the same pointer geometry.
pub(super) fn standard_address_width(target: ScalarTargetLayout) -> Option<u32> {
    match (target.pointer_size, target.pointer_alignment) {
        (4, 4) => Some(32),
        (8, 8) => Some(64),
        _ => None,
    }
}

/// The current raw offset lowering is an in-bounds GEP using the selected
/// target's native index width. Its signed count and byte product must fit
/// before we can certify an address, even if it is inside the logical extent.
fn encoded_offset(path: &PathCondition, count: &Value, stride: u64, target: ScalarTargetLayout)
    -> Option<Condition>
{
    let layout_width = standard_address_width(target)?;
    let half = num_bigint::BigInt::from(1_u8) << (layout_width - 1);
    // A byte displacement that fits implies that its count fits for any
    // positive stride. Zero-sized elements still have an index operand.
    let displacement = RawByteAddress::zero().index(path, count, stride.max(1))?;
    Some(Condition::And(
        Box::new(displacement.compare(&RawByteAddress::at(Term::constant(-&half)), path, Relation::Ge)?),
        Box::new(displacement.compare(&RawByteAddress::at(Term::constant(half - 1_u8)), path, Relation::Le)?),
    ))
}

/// Read only bytes that actually occur in the literal. An interval with one
/// repeated byte contributes one symbolic lane rather than one lane per index.
fn read_literal_bytes(
    text: &str, position: &RawByteAddress, path: &PathCondition,
) -> Option<(Vec<(PathCondition, Value)>, Vec<PathCondition>)> {
    let bytes = text.as_bytes();
    let bounds = position.difference_bounds(&RawByteAddress::zero(), path);
    if let Some(index) = bounds.low.as_ref().filter(|low| Some(*low) == bounds.high.as_ref()) {
        let byte = usize::try_from(index.clone()).ok().and_then(|index| bytes.get(index));
        return Some(match byte {
            Some(byte) => (vec![(path.clone(), Value::Integer(Term::constant(*byte)))], Vec::new()),
            None => (Vec::new(), vec![path.clone()]),
        });
    }
    let span = |start: usize, end: usize| -> Option<Condition> {
        let start = RawByteAddress::at(Term::constant(u64::try_from(start).ok()?));
        let end = RawByteAddress::at(Term::constant(u64::try_from(end).ok()?));
        Some(Condition::And(Box::new(position.compare(&start, path, Relation::Ge)?),
            Box::new(position.compare(&end, path, Relation::Lt)?)))
    };
    let valid = span(0, bytes.len())?;
    let outside = path.refine(&valid, false);
    if path.fact(&valid) == super::ConditionFact::AlwaysFalse { return Some((Vec::new(), outside)); }
    let start = bounds.low.and_then(|x| usize::try_from(x).ok()).unwrap_or(0).min(bytes.len());
    let end = bounds.high.and_then(|x| usize::try_from(x).ok()).and_then(|x| x.checked_add(1))
        .unwrap_or(bytes.len()).min(bytes.len());
    let mut at = start;
    let mut values = Vec::new();
    for run in bytes.get(start..end)?.chunk_by(|a, b| a == b) {
        let next = at + run.len();
        let lane = span(at, next)?;
        values.extend(path.refine(&lane, true).into_iter()
            .map(|path| (path, Value::Integer(Term::constant(run[0])))));
        at = next;
    }
    Some((values, outside))
}

fn generated_disjoint(
    start: &RawByteAddress, end: &RawByteAddress, offset: &RawByteAddress, width: u64, path: &PathCondition,
) -> Option<Condition> {
    Some(Condition::Or(
        Box::new(offset.translated(width).compare(start, path, Relation::Le)?),
        Box::new(end.compare(offset, path, Relation::Le)?),
    ))
}

fn project_stored_array_element(
    write: &TypedRawWrite<'_>, element: &SemanticType, layout: &ScalarLayout, offset: &RawByteAddress,
    path: &PathCondition,
) -> Option<super::ArrayProjection> {
    let (SemanticType::Array { element: stored, length }, Value::Array(array)) = (write.ty, write.value)
        else { return None; };
    if stored.as_ref() != element || layout.size == 0 || write.width != layout.size.checked_mul(*length)?
        || u64::try_from(array.authored_length()).ok()? != *length
    { return None; }
    let index = offset.relative_element(write.offset, path, layout.size)?;
    let projected = array.project_index(path, &index);
    // A newer whole-array write shadows the older history. If the lane
    // cannot be projected over every inside state, it cannot borrow bytes.
    if !path.uncovered_by(projected.values.iter().map(|(state, _)| state).chain(&projected.outside)).is_empty() {
        return None;
    }
    Some(projected)
}

pub(super) fn prepared_record_geometry(
    evaluator: &mut PreparedExecution<'_>, selected_target: ScalarTargetLayout, owner: &SemanticNominalId,
) -> Option<Vec<(super::super::SemanticField, u64, ScalarLayout)>> {
    let SemanticLookup::Found(SemanticDefinition::Struct { fields, bit_backing: None, .. }) =
        evaluator.nominal_definition(owner) else { return None; };
    let SemanticLookup::Found(SemanticLayout::Struct { target, fields: geometry, .. }) =
        evaluator.nominal_layout(owner) else { return None; };
    if target != selected_target || geometry.len() != fields.len() { return None; }
    fields.into_iter().zip(geometry).map(|(field, (offset, layout))| {
        if field.bits.is_some() { return None; }
        Some((field, offset?, layout?))
    }).collect()
}

/// Use the actual layout of each parent record and the same array
/// coordinate transfer as an ordinary read. A symbolic byte address can
/// project a lane when the *whole* path identifies one typed field and
/// the array's existing value covers every selected coordinate.
fn project_stored_array_field(
    evaluator: &mut PreparedExecution<'_>, target: ScalarTargetLayout, write: &TypedRawWrite<'_>,
    address: &RawByteAddress, wanted: &SemanticType, layout: &ScalarLayout, path: &PathCondition,
) -> Option<Vec<(PathCondition, Value)>> {
    let (mut ty, mut value, mut base, mut width) =
        (write.ty.clone(), write.value, write.offset.clone(), write.width);
    loop {
        match (ty, value) {
            (SemanticType::Struct { module, name }, Value::Record(record)) => {
                let owner = SemanticNominalId { module, name, kind: SemanticNominalKind::Struct };
                let mut selected = None;
                for (field, offset, field_layout) in prepared_record_geometry(evaluator, target, &owner)? {
                    let Some(end) = offset.checked_add(field_layout.size) else { continue; };
                    if field_layout.size < layout.size || end > width { continue; }
                    let start = base.translated(offset);
                    let inside = Condition::And(
                        Box::new(address.compare(&start, path, Relation::Ge)?),
                        Box::new(address.translated(layout.size).compare(&base.translated(end), path, Relation::Le)?),
                    );
                    if path.fact(&inside) != super::ConditionFact::AlwaysTrue { continue; }
                    if selected.replace((field, start, field_layout.size)).is_some() { return None; }
                }
                let (field, start, size) = selected?;
                value = record.field(&owner, &field.name)?;
                ty = field.ty;
                base = start;
                width = size;
            }
            (SemanticType::Array { element, length }, Value::Array(array)) if element.as_ref() == wanted => {
                if layout.size == 0 || width != layout.size.checked_mul(length)?
                    || u64::try_from(array.authored_length()).ok()? != length { return None; }
                let index = address.relative_element(&base, path, layout.size)?;
                let results = array.project_index(path, &index);
                if !results.outside.is_empty() || !results.unresolved.is_empty()
                    || !path.uncovered_by(results.values.iter().map(|(covered, _)| covered)).is_empty()
                { return None; }
                return Some(results.values);
            }
            _ => return None,
        }
    }
}

/// Project an exact typed lane inside a previously stored aggregate.
/// Padding, partial lanes and unresolved layout never license a value.
fn project_stored_aggregate(
    evaluator: &mut PreparedExecution<'_>, target: ScalarTargetLayout,
    stored: &TypedRawWrite<'_>, mut start: u64, wanted: &SemanticType, width: u64,
    path: &PathCondition,
) -> Option<Value> {
    let (mut ty, mut current, mut stored_width) = (stored.ty.clone(), stored.value.clone(), stored.width);
    loop {
        if start == 0 && &ty == wanted && stored_width == width { return Some(current); }
        let finish = start.checked_add(width)?;
        match (ty, current) {
            (SemanticType::Struct { module, name }, Value::Record(record)) => {
                let owner = SemanticNominalId { module, name, kind: SemanticNominalKind::Struct };
                let fields = prepared_record_geometry(evaluator, target, &owner)?;
                let mut candidates = fields.into_iter().filter(|(_, offset, layout)|
                    layout.size != 0 && start >= *offset
                        && offset.checked_add(layout.size).is_some_and(|end| finish <= end));
                let (member, begin, layout) = candidates.next()?;
                if candidates.next().is_some() { return None; }
                current = record.field(&owner, &member.name)?.clone();
                ty = member.ty;
                stored_width = layout.size;
                start -= begin;
            }
            (SemanticType::Array { element, length }, Value::Array(array)) => {
                if length == 0 || u64::try_from(array.authored_length()).ok()? != length
                    || stored_width % length != 0 || finish > stored_width { return None; }
                let stride = stored_width / length;
                let position = start.checked_div(stride)?;
                let relative = start % stride;
                if relative.checked_add(width)? > stride { return None; }
                let mut projected = array.project_index(path, &Term::constant(position).into());
                if !projected.outside.is_empty() || !projected.unresolved.is_empty()
                    || projected.values.len() != 1 { return None; }
                let (covered, value) = projected.values.pop()?;
                if !covered.covers(path) { return None; }
                ty = *element;
                current = value;
                stored_width = stride;
                start = relative;
            }
            _ => return None,
        }
    }
}

// Exact limits of the standard allocator protocol, not analysis quotas.
pub(super) const STANDARD_ALLOCATION_BYTE_LIMIT: u64 = u32::MAX as u64;
const STANDARD_ALLOCATION_MAX_ALIGNMENT: u64 = 0x8000_0000;

/// A nonnull power-of-two aligned byte address is at least the alignment.
/// Its requested bytes must fit in the remaining address space. This is
/// independent of allocator headers, heap placement, and available capacity.
fn standard_success_byte_limit(target: ScalarTargetLayout, alignment: u64) -> Option<u64> {
    if !alignment.is_power_of_two() || alignment > STANDARD_ALLOCATION_MAX_ALIGNMENT { return None; }
    if target.pointer_size >= 8 { return Some(STANDARD_ALLOCATION_BYTE_LIMIT); }
    let address_count = 1_u64 << (target.pointer_size * 8);
    if alignment >= address_count { return None; }
    Some(STANDARD_ALLOCATION_BYTE_LIMIT.min(address_count - alignment))
}

pub(super) fn allocation_array_success(
    path: &PathCondition, extent: &super::ArrayIndex, element: &ScalarLayout, target: ScalarTargetLayout,
) -> Option<Vec<PathCondition>> {
    let Some(limit) = standard_success_byte_limit(target, element.alignment) else { return Some(Vec::new()); };
    let bound = limit.checked_div(element.size).unwrap_or(u64::MAX);
    Some(path.refine(&extent.bounded_by(path, &bound.into())?, true))
}

#[derive(Default)]
struct AllocationRequests {
    valid: Vec<(PathCondition, u64)>,
    open: Vec<PathCondition>,
}

pub(super) fn allocation_requests(
    path: &PathCondition, extent: &RawByteAddress, align: &Value, target: ScalarTargetLayout,
) -> Option<Vec<(PathCondition, u64)>> {
    let result = classify_allocation_requests(path, Some(extent), None, align, target);
    result.open.is_empty().then_some(result.valid)
}

fn allocation_size(path: &PathCondition, extent: &RawByteAddress, limit: u64) -> Option<Condition> {
    Some(Condition::And(
        Box::new(extent.compare(&RawByteAddress::zero(), path, Relation::Ge)?),
        Box::new(extent.compare(&RawByteAddress::at(Term::constant(limit)), path, Relation::Le)?),
    ))
}

fn classify_allocation_requests(
    path: &PathCondition, extent: Option<&RawByteAddress>, size: Option<&Value>, align: &Value,
    target: ScalarTargetLayout,
) -> AllocationRequests {
    let checked_extent = extent.and_then(|extent| allocation_size(path, extent, STANDARD_ALLOCATION_BYTE_LIMIT));
    let states = match &checked_extent {
        Some(condition) => path.refine(condition, true),
        None => vec![path.clone()],
    };
    let mut result = AllocationRequests::default();
    for state in states {
        let Some(bounds) = super::pure::integer_bounds(&state, align) else {
            result.open.push(state);
            continue;
        };
        let mut unknown_alignment = false;
        for exponent in 0..=31 {
            // This is the runtime ABI's entire admissible alignment set,
            // independent of the number of symbolic size/argument values.
            let value = 1_u64 << exponent;
            let Some(limit) = standard_success_byte_limit(target, value) else { continue; };
            let n = num_bigint::BigInt::from(value);
            if bounds.low.as_ref().is_some_and(|low| &n < low)
                || bounds.high.as_ref().is_some_and(|high| &n > high) { continue; }
            let datum = Value::Integer(Term::constant(value));
            let Some(equality) = state.observed_equality_condition(align, &datum) else {
                unknown_alignment = true;
                continue;
            };
            for arrived in state.refine(&equality, true) {
                if checked_extent.is_some() && limit == STANDARD_ALLOCATION_BYTE_LIMIT {
                    result.valid.push((arrived, value));
                } else if let Some(size) = extent.and_then(|extent| allocation_size(&arrived, extent, limit)) {
                    result.valid.extend(arrived.refine(&size, true).into_iter().map(|row| (row, value)));
                } else if let (Some(_), Some(Value::DivisorMultiple(multiple))) = (extent, size) {
                    if let Some((within, outside)) = multiple.unsigned_extent_cuts(
                        &arrived, &limit.into(),
                    ) {
                        result.valid.extend(arrived.refine(&within, true).into_iter().map(|row| (row, value)));
                        for row in arrived.refine(&within, false) {
                            result.open.extend(row.refine(&outside, false));
                        }
                    } else { result.open.push(arrived); }
                } else { result.open.push(arrived); }
            }
        }
        if unknown_alignment { result.open.push(state); }
    }
    result
}



#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_and_heap_disjointness_requires_two_live_interior_bytes() {
        let path = PathCondition::default();
        let mut ids = EvaluationIds::default();
        let mut memory = Memory::default();
        let cell = memory.reserve(&mut ids);
        let at = |n: u64| RawByteAddress::at(Term::constant(n));
        let raw = |i| Value::Place(SymbolicPlace::Raw { allocation: cell.clone(), offset: at(i) });
        let literal = |text: &str, i| Value::Place(SymbolicPlace::StaticUtf8 { text: Arc::from(text), offset: at(i) });
        let storage = |n| Value::RawAllocation(RawAllocation::allocate(at(n), 1, ScalarTargetLayout::NATIVE64));
        assert!(memory.write(&mut ids, &cell, storage(1)));
        let byte = literal("é", 1);
        assert!(disjoint_live_addresses(&path, &memory, &byte, &raw(0)));
        assert!(!disjoint_live_addresses(&path, &memory, &byte, &raw(1)));
        assert!(!disjoint_live_addresses(&path, &memory, &literal("é", 2), &raw(0)));
        assert!(!disjoint_live_addresses(&path, &memory, &literal("", 0), &raw(0)));
        assert!(!disjoint_live_addresses(&path, &memory, &byte, &literal("é", 1)));
        assert!(memory.release(&mut ids, &cell));
        assert!(!disjoint_live_addresses(&path, &memory, &raw(0), &byte));
    }

    #[test]
    fn raw_byte_store_keeps_exact_typed_reads_separate_from_unknown_data() {
        let path = PathCondition::default();
        let root = RawAllocation::allocate(RawByteAddress::at(Term::constant(16)), 4, ScalarTargetLayout::NATIVE64);
        let word = ScalarLayout { size: 4, alignment: 4 };
        let byte = ScalarLayout { size: 1, alignment: 1 };
        let u32_ty = SemanticType::Primitive(SemanticPrimitive::U32);
        let u8_ty = SemanticType::Primitive(SemanticPrimitive::U8);
        let at = RawByteAddress::zero();
        let answer = Value::Integer(Term::constant(257));
        let (mut stored, outside) = root.written(&path, &at, &u32_ty, &word, &answer).unwrap();
        assert!(outside.is_empty());
        let (path, stored) = stored.remove(0);
        let (read, outside) = stored.read(&path, &at, &u32_ty, &word).unwrap();
        assert!(outside.is_empty());
        assert!(matches!(&read[..], [(_, Value::Integer(n))] if n == &Term::constant(257)));
        let (mut overlay, outside) = stored.written(&path, &RawByteAddress::at(Term::constant(1)), &u8_ty, &byte,
            &Value::Integer(Term::constant(0))).unwrap();
        assert!(outside.is_empty());
        let (path, overlay) = overlay.remove(0);
        let (read, outside) = overlay.read(&path, &at, &u32_ty, &word).unwrap();
        assert!(outside.is_empty());
        assert!(matches!(&read[..], [(_, Value::Integer(n))] if n == &Term::constant(1)));
    }

    #[test]
    fn a_shadowed_disagreeing_donor_lane_does_not_hide_the_final_typed_view() {
        use super::super::{InitializedArray, Variable};
        let i = Term::variable(Variable(0));
        let path = PathCondition::default().constrain_integer(&i, 0, 1).unwrap();
        let at = RawByteAddress::zero();
        let element = SemanticType::Primitive(SemanticPrimitive::U32);
        let ty = |length| SemanticType::Array { element: Box::new(element.clone()), length };
        let layout = |size| ScalarLayout { size, alignment: 4 };
        let n = |x: u32| Value::Integer(Term::constant(x));
        let image = |values: &[u32]| InitializedArray::from_values(values.iter().copied().map(n).collect());
        let root = RawAllocation::allocate(at.translated(16), 4, ScalarTargetLayout::NATIVE64);
        let store = |base: &RawAllocation, offset, ty: &SemanticType, size, value| {
            let (mut rows, outside) = base.written(&path, &at.translated(offset), ty, &layout(size), &value).unwrap();
            assert!(outside.is_empty() && rows.len() == 1);
            rows.pop().unwrap().1
        };
        let whole = |base: &RawAllocation, arrival: &PathCondition|
            base.complete_typed_array_view(arrival, &at, &Term::constant(4).into(), &element, &layout(4));
        let expect = |value: &Value, arrival: &PathCondition, expected: [u32; 4]| {
            let Value::Array(view) = value else { panic!("expected the prepared four-element image") };
            assert_eq!(view.authored_length(), expected.len());
            for (j, expected) in expected.into_iter().enumerate() {
                let lanes = view.project(arrival, &Term::constant(j));
                assert!(lanes.outside.is_empty() && lanes.unresolved.is_empty());
                assert!(arrival.uncovered_by(lanes.values.iter().map(|(p, _)| p)).is_empty());
                assert!(lanes.values.iter().all(|(_, v)| matches!(v, Value::Integer(t) if t == &Term::constant(expected))));
            }
        };

        let base = store(&root, 0, &ty(4), 16, Value::Array(image(&[17, 23, 29, 31])));
        let donor = image(&[41, 99]).written(i.clone(), n(99));
        let changed = store(&base, 4, &ty(2), 8, Value::Array(donor));
        let undecided = whole(&changed, &path);
        for (index, first) in [(0, 99), (1, 41)] {
            let lane = path.clone().constrain_integer(&i, index, index).unwrap();
            let expected = [17, first, 99, 31];
            expect(&whole(&changed, &lane).unwrap(), &lane, expected);
            // A precise symbolic view is allowed, but cannot reuse the
            // older 23 or silently select one of the two donor values.
            if let Some(view) = &undecided { expect(view, &lane, expected); }
        }
        let final_store = store(&changed, 4, &element, 4, n(53));
        expect(&whole(&final_store, &path).expect("the only disagreeing lane was overwritten"),
            &path, [17, 53, 99, 31]);

        // Equal in just one branch is not a shadow on the whole path.
        let address = at.index(&path, &Value::Integer(i.translate(1)), 4).unwrap();
        let (mut writes, outside) = changed.written(&path, &address, &element, &layout(4), &n(53)).unwrap();
        assert!(outside.is_empty() && writes.len() == 1);
        let conditional = writes.pop().unwrap().1;
        let shared = whole(&conditional, &path);
        for (index, expected) in [(0, [17, 53, 99, 31]), (1, [17, 41, 53, 31])] {
            let lane = path.clone().constrain_integer(&i, index, index).unwrap();
            expect(&whole(&conditional, &lane).unwrap(), &lane, expected);
            if let Some(view) = &shared { expect(view, &lane, expected); }
        }
        expect(&whole(&base, &path).unwrap(), &path, [17, 23, 29, 31]);
    }

    #[test]
    fn byte_array_versions_follow_selected_layout_without_reusing_unknown_bytes() {
        use super::super::{InitializedArray, Variable};
        let at = RawByteAddress::zero();
        let next = at.translated(1);
        let word = ScalarLayout { size: 2, alignment: 2 };
        let pair = ScalarLayout { size: 2, alignment: 1 };
        let byte = ScalarLayout { size: 1, alignment: 1 };
        let u16_ty = SemanticType::Primitive(SemanticPrimitive::U16);
        let u8_ty = SemanticType::Primitive(SemanticPrimitive::U8);
        let pair_ty = SemanticType::Array { element: Box::new(u8_ty.clone()), length: 2 };
        let n = |value: u8| Value::Integer(Term::constant(value));
        let image = |lo, hi| Value::Array(InitializedArray::from_values(vec![lo, hi]));
        let index = Term::variable(Variable(0));
        let path = PathCondition::default().constrain_integer(&index, 0, 1).unwrap();
        for (order, old, new) in [(ScalarByteOrder::Little, 0x3412_u16, 0x5612_u16),
                                  (ScalarByteOrder::Big, 0x1234_u16, 0x1256_u16)] {
            let target = ScalarTargetLayout { byte_order: order, ..ScalarTargetLayout::NATIVE64 };
            let root = RawAllocation::allocate(at.translated(2), 2, target);
            let store = |base: &RawAllocation, address, ty, layout, value: Value| {
                let (mut rows, outside) = base.written(&path, address, ty, layout, &value).unwrap();
                assert!(outside.is_empty() && rows.len() == 1);
                rows.pop().unwrap().1
            };
            let observe = |base: &RawAllocation, expected: u16| {
                let (rows, open) = base.read(&path, &at, &u16_ty, &word).unwrap();
                assert!(open.is_empty());
                assert!(matches!(rows.as_slice(), [(_, Value::Integer(term))] if term == &Term::constant(expected)));
            };
            let original = store(&root, &at, &pair_ty, &pair, image(n(0x12), n(0x34)));
            let updated = store(&original, &next, &u8_ty, &byte, n(0x56));
            observe(&original, old);
            observe(&updated, new);

            // Two possible source images: index 0 gained 0x99, or retained
            // 0x12. Even when a later scalar store fixes byte 1, no single
            // word may be recovered by consulting the older concrete pair.
            let ambiguous = InitializedArray::from_values(vec![n(0x12), n(0x34)])
                .written(index.clone(), n(0x99));
            let changed = store(&original, &at, &pair_ty, &pair, Value::Array(ambiguous));
            let changed = store(&changed, &next, &u8_ty, &byte, n(0x56));
            let (rows, open) = changed.read(&path, &at, &u16_ty, &word).unwrap();
            assert!(rows.is_empty());
            assert!(path.uncovered_by(open.iter()).is_empty());
            for (i, expected) in [(0, if order == ScalarByteOrder::Little { 0x5699 } else { 0x9956 }),
                                  (1, new)] {
                let lane = path.clone().constrain_integer(&index, i, i).unwrap();
                let (rows, open) = changed.read(&lane, &at, &u16_ty, &word).unwrap();
                assert!(open.is_empty());
                assert!(matches!(rows.as_slice(), [(_, Value::Integer(term))] if term == &Term::constant(expected)));
            }
            let unknown_byte = store(&original, &next, &u8_ty, &byte, Value::Integer(index.clone()));
            let (rows, open) = unknown_byte.read(&path, &at, &u16_ty, &word).unwrap();
            assert!(rows.is_empty());
            assert!(path.uncovered_by(open.iter()).is_empty());
            observe(&original, old);
        }
    }

    #[test]
    fn raw_allocation_partitions_legal_alignments_without_address_guessing() {
        let path = PathCondition::default();
        let size = Term::constant(u32::MAX);
        let n = |number| Value::Integer(Term::constant(number));
        assert!(allocation_requests(&path, &RawByteAddress::at(size.clone()), &n(3), ScalarTargetLayout::NATIVE64).unwrap().is_empty());
        assert!(allocation_requests(&path, &RawByteAddress::at(size.translate(1)), &n(8), ScalarTargetLayout::NATIVE64).unwrap().is_empty());
        assert_eq!(allocation_requests(&path, &RawByteAddress::at(size.clone()), &n(8), ScalarTargetLayout::NATIVE64).unwrap()[0].1, 8);
    }
}
