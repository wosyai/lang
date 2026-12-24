//! Export only the typed values an authored `.files` state selected.
//! Observation does not serialize or write files, and never attaches unrelated
//! compiler metadata or a replay to a user-selected state.

use super::{ConditionFact, FiniteOrder, PathCondition, PlaceObservations, PreparedExecution, Term, Value};
use super::super::{
    SemanticConstant, SemanticDefinition, SemanticLookup, SemanticNominalId, SemanticNominalKind, SemanticPrimitive, SemanticType,
};
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IntegerInterval {
    pub low: BigInt,
    pub high: BigInt,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct IntegerProgression {
    pub low: BigInt,
    pub high: BigInt,
    pub step: BigInt,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SelectedValue {
    Unit,
    Boolean(ConditionFact),
    Char(Vec<char>),
    Float32(Vec<u32>),
    Float64(Vec<u64>),
    FiniteScalar { order: FiniteOrder, intervals: Vec<IntegerInterval> },
    /// Ranked intervals union exact, integer-valued IEEE progressions.
    /// Fractional values between progression points are not feasible.
    FloatProgressions { order: FiniteOrder, intervals: Vec<IntegerInterval>, strides: Vec<IntegerProgression> },
    /// An exact union in the declared F64 type. F32-origin ranges use the
    /// embedded F32 lattice, not all F64 values between the endpoints.
    WidenedF32 {
        f64_intervals: Vec<IntegerInterval>,
        integer_strides: Vec<IntegerProgression>,
        f32_intervals: Vec<IntegerInterval>,
    },
    /// Exact union including real IEEE representation-rank strides,
    /// distinct from integer-valued floating progressions.
    FloatRankImage {
        order: FiniteOrder,
        intervals: Vec<IntegerInterval>,
        representation_strides: Vec<IntegerProgression>,
        integer_strides: Vec<IntegerProgression>,
        f32_intervals: Vec<IntegerInterval>,
        symbolic_bounds: Vec<IntegerInterval>,
    },
    Text(Vec<String>),
    ArtifactId(Vec<String>),
    GlobalRegion,
    Enumeration(Vec<SelectedVariant>),
    /// Ordered, non-overlapping intervals. A singleton is exact and
    /// separated intervals preserve alternatives across disjunctive paths.
    Integer(Vec<IntegerInterval>),
    /// A union of dense intervals and exact arithmetic progressions.
    /// The stride is part of the selected value, not hidden path metadata.
    IntegerProgressions { intervals: Vec<IntegerInterval>, strides: Vec<IntegerProgression> },
    /// An authored value can retain an exact enclosure as a symbolic
    /// placeholder without claiming that all enclosed values occur.
    IntegerObservations {
        intervals: Vec<IntegerInterval>,
        strides: Vec<IntegerProgression>,
        symbolic_bounds: Vec<IntegerInterval>,
    },
    IntegerWithSquares {
        intervals: Vec<IntegerInterval>,
        strides: Vec<IntegerProgression>,
        symbolic_bounds: Vec<IntegerInterval>,
        squares: Vec<super::SquareProgression>,
    },
    Record(Vec<(String, SelectedState)>),
    Array(Vec<SelectedState>),
    /// Distinct, actually initialized runtime array extents.
    ArrayAlternatives(Vec<Vec<SelectedState>>),
    /// Distinct observed array value forms (e.g. literal and generated).
    ArrayChoices(Vec<SelectedValue>),
    /// A complete certified sparse shape with exact selected lanes.
    /// The baseline is generated or fully symbolic, never a write trace.
    GeneratedArray(Vec<SelectedGeneratedArray>),
    /// Exact selected lanes of a sparse shape whose extent is still symbolic.
    VariableSparseArray(Vec<SelectedVariableSparseArray>),
    /// Final sparse cells observed at selected coordinates whose identity or
    /// availability is not a singleton. These are not a sequence of writes.
    PartiallyObservedSparseArray(Vec<SelectedSparseObservations>),
    SymbolicValue,
    /// An address is not a runtime integer or a diagnostic payload. Retain
    /// the established null alternatives without publishing cell identities.
    Pointer { null: bool, address: bool },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedGeneratedArray {
    pub length: BigInt,
    pub basis: GeneratedArrayBasis,
    pub overrides: Vec<(BigInt, SelectedState)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedVariableSparseArray {
    pub length: Box<SelectedState>,
    pub basis: GeneratedArrayBasis,
    pub overrides: Vec<(BigInt, SelectedState)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedSparseObservations {
    pub length: Box<SelectedState>,
    pub basis: GeneratedArrayBasis,
    pub cells: Vec<SelectedSparseCell>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedSparseCell {
    pub coordinate: SelectedState,
    pub value: SelectedState,
    pub may_be_outside_view: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GeneratedArrayBasis {
    Constant(Box<SelectedState>),
    Index,
    IndexQuotient(std::num::NonZeroU64),
    /// The element type's full initial domain, not one shared constant.
    Unwritten,
    /// Only the final typed lanes identified in this raw view are known.
    /// Do not assume that the other bytes were unwritten or initialized.
    RawBacking,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedVariant {
    pub name: String,
    pub payload: Vec<SelectedState>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedState {
    pub ty: SemanticType,
    pub value: SelectedValue,
}

type SelectionRow<'a> = (PathCondition, Value, Option<&'a PlaceObservations>);

impl PreparedExecution<'_> {
    /// Observe a single explicit typed selection over its feasible values.
    /// An empty or unfinished selection is not an exported state.
    pub fn select_state(&mut self, ty: &SemanticType, values: &[(PathCondition, Value)])
        -> Option<SelectedState>
    {
        let rows: Vec<_> = values.iter().map(|(path, value)| (path.clone(), value.clone(), None)).collect();
        self.select_observed_state(ty, &rows)
    }

    pub(super) fn select_observed_state(&mut self, ty: &SemanticType, values: &[SelectionRow<'_>])
        -> Option<SelectedState>
    {
        if values.is_empty() { return None; }
        let known = match ty {
            SemanticType::TypeParameter(slot) => {
                if values.iter().any(|(_, value, _)| !matches!(value, Value::Parametric { parameter, .. }
                    if parameter == slot)) { return None; }
                SelectedValue::SymbolicValue
            }
            SemanticType::Primitive(SemanticPrimitive::Unit) => {
                if values.iter().any(|(_, value, _)| !matches!(value, Value::Unit)) { return None; }
                SelectedValue::Unit
            }
            SemanticType::Primitive(SemanticPrimitive::StorageRegion) => {
                if values.iter().any(|(_, value, _)| !matches!(value, Value::GlobalRegion)) { return None; }
                SelectedValue::GlobalRegion
            }
            SemanticType::Primitive(SemanticPrimitive::ArtifactId) =>
                SelectedValue::ArtifactId(unique(values, |value| match value {
                    Value::ArtifactId(name) => Some(name.to_string()), _ => None,
                })?),
            SemanticType::Primitive(SemanticPrimitive::Bool) => {
                let mut yes = false;
                let mut no = false;
                for (path, value, _) in values {
                    match path.fact(value.as_bool()?) {
                        ConditionFact::AlwaysTrue => yes = true,
                        ConditionFact::AlwaysFalse => no = true,
                        ConditionFact::BothPossible => { yes = true; no = true; }
                    }
                }
                SelectedValue::Boolean(match (yes, no) {
                    (true, false) => ConditionFact::AlwaysTrue,
                    (false, true) => ConditionFact::AlwaysFalse,
                    _ => ConditionFact::BothPossible,
                })
            }
            SemanticType::Primitive(primitive) if super::IntegerType::from_primitive(*primitive).is_some() => {
                let mut intervals = Vec::with_capacity(values.len());
                let mut strides = BTreeSet::new();
                let mut symbolic_bounds = Vec::new();
                let mut squares = BTreeSet::new();
                for (path, value, _) in values {
                    if let Value::IntegerProduct(product) = value {
                        if let Some(images) = product.square_progressions(path) {
                            if let Some(first) = images.first().and_then(super::SquareProgression::singleton)
                                .filter(|first| images.iter().all(|image| image.singleton().as_ref() == Some(first)))
                            {
                                intervals.push(IntegerInterval { low: first.clone(), high: first });
                            } else { squares.extend(images); }
                            continue;
                        }
                    }
                    if let Value::MachineResidue(value) = value {
                        if let Some((bounds, step)) = value.complete_progression(path) {
                            let (low, high) = (bounds.low?, bounds.high?);
                            if low == high || step == BigInt::from(1) { intervals.push(IntegerInterval { low, high }); }
                            else { strides.insert(IntegerProgression { low, high, step }); }
                        } else {
                            let bounds = value.extrema(path)?;
                            let (low, high) = (bounds.low?, bounds.high?);
                            if low == high { intervals.push(IntegerInterval { low, high }); }
                            else { symbolic_bounds.push(IntegerInterval { low, high }); }
                        }
                        continue;
                    }
                    if let Value::FloatIntegerProjection(image) = value {
                        if let Some((dense, bands)) = project_float_integer(path, image) {
                            intervals.extend(dense);
                            strides.extend(bands);
                        } else {
                            let bounds = image.bounds(path)?;
                            symbolic_bounds.push(IntegerInterval { low: bounds.low?, high: bounds.high? });
                        }
                        continue;
                    }
                    let bounds = super::pure::integer_bounds(path, value)?;
                    let low = bounds.low?;
                    let high = bounds.high?;
                    if matches!(value, Value::IntegerProduct(_) | Value::ReciprocalQuotient(_) | Value::DivisorRemainder(_) | Value::DivisorMultiple(_)) && low != high {
                        // Nonlinear arithmetic can have holes even over
                        // dense input intervals. Keep a symbolic envelope.
                        symbolic_bounds.push(IntegerInterval { low, high });
                        continue;
                    }
                    let step = exact_integer_step(value);
                    if let Some(step) = step.filter(|step| low != high && step > &BigInt::from(1)) {
                        strides.insert(IntegerProgression { low, high, step });
                        continue;
                    }
                    intervals.push(IntegerInterval { low, high });
                }
                let intervals = disjoint(intervals);
                if !squares.is_empty() {
                    SelectedValue::IntegerWithSquares { intervals, strides: strides.into_iter().collect(),
                        symbolic_bounds: disjoint(symbolic_bounds), squares: squares.into_iter().collect() }
                } else if !symbolic_bounds.is_empty() {
                    SelectedValue::IntegerObservations { intervals, strides: strides.into_iter().collect(),
                        symbolic_bounds: disjoint(symbolic_bounds) }
                } else if strides.is_empty() { SelectedValue::Integer(intervals) }
                else { SelectedValue::IntegerProgressions { intervals, strides: strides.into_iter().collect() } }
            }
            SemanticType::Primitive(SemanticPrimitive::Char) => {
                if let Some(exact) = unique(values, |value| match value { Value::Char(ch) => Some(*ch), _ => None }) {
                    SelectedValue::Char(exact)
                } else { select_ranked(FiniteOrder::Char, values)? }
            }
            SemanticType::Primitive(SemanticPrimitive::F32) => {
                if let Some(exact) = exact_float_cells(values, |value| match value { Value::Float32(bits) => Some(bits), _ => None }) {
                    SelectedValue::Float32(exact)
                } else { select_ranked(FiniteOrder::F32, values)? }
            }
            SemanticType::Primitive(SemanticPrimitive::F64) => {
                if let Some(exact) = exact_float_cells(values, |value| match value { Value::Float64(bits) => Some(bits), _ => None }) {
                    SelectedValue::Float64(exact)
                } else { select_ranked(FiniteOrder::F64, values)? }
            }
            SemanticType::Enum { module, name } => {
                let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Enum };
                let SemanticLookup::Found(SemanticDefinition::Enum { variants, .. }) =
                    self.nominal_definition(&owner) else { return None; };
                let mut seen = BTreeMap::<_, Vec<_>>::new();
                for (path, value, observations) in values {
                    let Value::Enumeration(value) = value else { return None; };
                    if value.owner != owner { return None; }
                    seen.entry(value.tag).or_default().push((path, &value.payload, *observations));
                }
                let mut selected = Vec::with_capacity(seen.len());
                for (tag, instances) in seen {
                    let variant = variants.iter().find(|row| row.tag == tag)?;
                    if instances.iter().any(|(_, payload, _)| payload.len() != variant.payload.len()) { return None; }
                    let mut payload = Vec::with_capacity(variant.payload.len());
                    for (position, ty) in variant.payload.iter().enumerate() {
                        let candidates = instances.iter().map(|(path, payload, observations)|
                            ((*path).clone(), payload[position].clone(), *observations)).collect::<Vec<_>>();
                        payload.push(self.select_observed_state(ty, &candidates)?);
                    }
                    selected.push(SelectedVariant { name: variant.name.clone(), payload });
                }
                SelectedValue::Enumeration(selected)
            }
            SemanticType::Struct { module, name } if module.package == "std" && name == "utf8"
                && values.iter().all(|(_, value, _)| matches!(value, Value::Text(_))) =>
            {
                SelectedValue::Text(unique(values, |value| match value {
                    Value::Text(text) => Some(text.to_string()), _ => None,
                })?)
            }
            SemanticType::Struct { module, name } => {
                let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: SemanticNominalKind::Struct };
                let SemanticLookup::Found(SemanticDefinition::Struct { fields, .. }) =
                    self.nominal_definition(&owner) else { return None; };
                let mut selected = Vec::with_capacity(fields.len());
                for field in fields {
                    let candidates = values.iter().map(|(path, value, observations)| {
                        let Value::Record(record) = value else { return None; };
                        Some((path.clone(), record.field(&owner, &field.name)?.clone(), *observations))
                    }).collect::<Option<Vec<_>>>()?;
                    selected.push((field.name, self.select_observed_state(&field.ty, &candidates)?));
                }
                SelectedValue::Record(selected)
            }
            SemanticType::RawPointer(_) | SemanticType::CheckedReference { .. } => {
                let mut null = false;
                let mut address = false;
                for (path, value, _) in values {
                    match value {
                        Value::OpaqueRawPointer(input) if matches!(ty, SemanticType::RawPointer(_)) => {
                            let fact = path.fact(&super::Condition::Generated(input.clone()));
                            null |= fact != ConditionFact::AlwaysTrue;
                            address |= fact != ConditionFact::AlwaysFalse;
                        }
                        Value::OpaqueCheckedReference(reference) if reference.ty() == ty => {
                            let fact = path.fact(&reference.presence());
                            null |= fact != ConditionFact::AlwaysTrue;
                            address |= fact != ConditionFact::AlwaysFalse;
                        }
                        Value::Null => null = true,
                        Value::Place(place) if place.has_address() => address = true,
                        _ => return None, // No observation, no invented value.
                    }
                }
                SelectedValue::Pointer { null, address }
            }
            SemanticType::Array { element, .. } | SemanticType::RuntimeArray { element } => {
                let expected_length = match ty {
                    SemanticType::Array { length, .. } => Some(usize::try_from(*length).ok()?),
                    _ => None,
                };
                if values.iter().any(|(_, value, _)| matches!(value, Value::ReboundArray(_))) {
                    if !matches!(ty, SemanticType::RuntimeArray { .. }) { return None; }
                    let (rebound, other): (Vec<_>, Vec<_>) = values.iter().cloned()
                        .partition(|(_, value, _)| matches!(value, Value::ReboundArray(_)));
                    let projected = self.select_rebound_arrays(ty, element, &rebound)?.value;
                    let value = if other.is_empty() { projected } else {
                        let other = self.select_observed_state(ty, &other)?.value;
                        SelectedValue::ArrayChoices(vec![other, projected])
                    };
                    return Some(SelectedState { ty: ty.clone(), value });
                }
                if values.iter().any(|(_, value, _)| matches!(value, Value::SparseArray(_))) {
                    if values.iter().all(|(_, value, _)| matches!(value, Value::SparseArray(_))) {
                        return self.select_generated_arrays(ty, element, expected_length, values);
                    }
                    let (generated, dense): (Vec<_>, Vec<_>) = values.iter().cloned()
                        .partition(|(_, value, _)| matches!(value, Value::SparseArray(_)));
                    let generated = self.select_generated_arrays(ty, element, expected_length, &generated)?.value;
                    let dense = self.select_observed_state(ty, &dense)?.value;
                    let value = if generated == dense { dense } else { SelectedValue::ArrayChoices(vec![dense, generated]) };
                    return Some(SelectedState { ty: ty.clone(), value });
                }
                let mut shapes = BTreeMap::<usize, Vec<_>>::new();
                for (path, value, observations) in values {
                    let Value::Array(array) = value else { return None; };
                    let length = array.authored_length();
                    if expected_length.is_some_and(|expected| length != expected) { return None; }
                    shapes.entry(length).or_default().push((path, array, *observations));
                }
                let mut alternatives = Vec::with_capacity(shapes.len());
                for (length, arrays) in shapes {
                    let mut selected = Vec::with_capacity(length);
                    for index in 0..length {
                        let index = Term::constant(index);
                        let mut candidates = Vec::new();
                        for (path, array, observations) in &arrays {
                            let selected = array.project(path, &index);
                            if !selected.outside.is_empty() || !selected.unresolved.is_empty() { return None; }
                            candidates.extend(selected.values.into_iter().map(|(path, value)| (path, value, *observations)));
                        }
                        selected.push(self.select_observed_state(element, &candidates)?);
                    }
                    alternatives.push(selected);
                }
                if alternatives.len() == 1 { SelectedValue::Array(alternatives.pop()?) }
                else { SelectedValue::ArrayAlternatives(alternatives) }
            }
            _ => return None,
        };
        Some(SelectedState { ty: ty.clone(), value: known })
    }
    fn select_generated_arrays(
        &mut self,
        ty: &SemanticType,
        element: &SemanticType,
        expected_length: Option<usize>,
        values: &[SelectionRow<'_>],
    ) -> Option<SelectedState> {
        use super::cells::ArrayInitial;
        let mut alternatives = Vec::new();
        let mut variable = Vec::new();
        let mut partial = Vec::new();
        let mut empty = false;
        for (path, value, observations) in values {
            let Value::SparseArray(array) = value else { return None; };
            if &array.cells.element != element { return None; }
            let length = array.extent.singleton(path);
            let nonnegative = length.as_ref().is_some_and(|value| value >= &BigInt::ZERO)
                || array.extent.bounds(path).low.as_ref().is_some_and(|value| value >= &BigInt::ZERO)
                || array.extent.against_constant(path, &BigInt::ZERO, super::Relation::Ge)
                    .is_some_and(|test| path.fact(&test) == ConditionFact::AlwaysTrue);
            if !nonnegative || expected_length.is_some_and(|fixed| length.as_ref() != Some(&fixed.into())) {
                return None;
            }
            if length.as_ref() == Some(&BigInt::ZERO) {
                empty = true;
                continue;
            }
            let basis = match array.cells.generated_baseline() {
                Some(ArrayInitial::Constant(value)) => GeneratedArrayBasis::Constant(Box::new(
                    self.select_observed_state(element, &[(path.clone(), value.as_ref().clone(), *observations)])?,
                )),
                Some(ArrayInitial::Index) if element == &SemanticType::Primitive(SemanticPrimitive::U64) =>
                    GeneratedArrayBasis::Index,
                Some(ArrayInitial::IndexQuotient(divisor)) if element == &SemanticType::Primitive(SemanticPrimitive::U64) =>
                    GeneratedArrayBasis::IndexQuotient(*divisor),
                None if observations.is_some() && array.cells.has_unwritten_baseline() => GeneratedArrayBasis::Unwritten,
                _ => return None,
            };
            // Only final selected cells appear in the report, not its
            // write history or other arrays from the same snapshot.
            let mut final_cells = BTreeMap::<BigInt, &Value>::new();
            let in_view = |index: &BigInt| {
                if index < &BigInt::ZERO { return Some(false); }
                if let Some(length) = &length { return Some(index < length); }
                let present = array.extent.against_constant(path, index, super::Relation::Gt)?;
                match path.fact(&present) {
                    ConditionFact::AlwaysTrue => Some(true),
                    ConditionFact::AlwaysFalse => Some(false),
                    ConditionFact::BothPossible => None,
                }
            };
            let initial = if matches!(basis, GeneratedArrayBasis::Unwritten) {
                observations.iter().flat_map(|current| current.report_initial_reads(&array.cells.instance))
                    .collect::<Vec<_>>()
            } else { Vec::new() };
            if initial.iter().any(|read| read.element != element) { return None; }
            let mut unsettled = false;
            for (index, value) in array.cells.writes() {
                match index.singleton(path).and_then(|index| Some((in_view(&index)?, index))) {
                    Some((true, index)) => { final_cells.entry(index).or_insert(value); },
                    Some((false, _)) => (),
                    None => { unsettled = true; break; },
                }
            }
            if !unsettled && matches!(basis, GeneratedArrayBasis::Unwritten) {
                let mut observed = BTreeMap::<BigInt, &Value>::new();
                for read in &initial {
                    let Some((present, index)) = read.index.singleton(path).and_then(|index| Some((in_view(&index)?, index)))
                        else { unsettled = true; break; };
                    if !present || final_cells.contains_key(&index) { continue; }
                    if let Some(before) = observed.insert(index, read.value) {
                        if !path.same_observed_value(before, read.value) { unsettled = true; break; }
                    }
                }
                if !unsettled { final_cells.extend(observed); }
            }
            if unsettled {
                let length = Box::new(self.select_observed_state(
                    &SemanticType::Primitive(SemanticPrimitive::U64),
                    &[(path.clone(), array.extent.value(), *observations)],
                )?);
                let cells = self.project_sparse_cells(array, element, path, *observations, &initial, final_cells)?;
                let selected = SelectedSparseObservations { length, basis, cells };
                if !partial.contains(&selected) { partial.push(selected); }
                continue;
            }
            let overrides = final_cells.into_iter().map(|(index, value)| Some((index,
                self.select_observed_state(element, &[(path.clone(), value.clone(), *observations)])?
            ))).collect::<Option<Vec<_>>>()?;
            if let Some(length) = length {
                let selected = SelectedGeneratedArray { length, basis, overrides };
                if !alternatives.contains(&selected) { alternatives.push(selected); }
            } else {
                let length = Box::new(self.select_observed_state(
                    &SemanticType::Primitive(SemanticPrimitive::U64),
                    &[(path.clone(), array.extent.value(), *observations)],
                )?);
                let selected = SelectedVariableSparseArray { length, basis, overrides };
                if !variable.contains(&selected) { variable.push(selected); }
            }
        }
        let mut kinds = Vec::new();
        if empty { kinds.push(SelectedValue::Array(Vec::new())); }
        if !alternatives.is_empty() { kinds.push(SelectedValue::GeneratedArray(alternatives)); }
        if !variable.is_empty() { kinds.push(SelectedValue::VariableSparseArray(variable)); }
        if !partial.is_empty() { kinds.push(SelectedValue::PartiallyObservedSparseArray(partial)); }
        let value = match kinds.len() {
            0 => return None,
            1 => kinds.pop()?,
            _ => SelectedValue::ArrayChoices(kinds),
        };
        Some(SelectedState { ty: ty.clone(), value })
    }

    fn select_rebound_arrays(
        &mut self, ty: &SemanticType, element: &SemanticType, values: &[SelectionRow<'_>],
    ) -> Option<SelectedState> {
        let coordinate_type = SemanticType::Primitive(SemanticPrimitive::U64);
        let mut selected = Vec::new();
        let mut complete = Vec::new();
        for (path, value, observations) in values {
            let Value::ReboundArray(view) = value else { return None; };
            let (backing, base, layout, extent) = view.authored_backing((*observations)?, element, self.prepared)?;
            let inside = backing.backing_range_for_value(path, base, &extent.value(), layout)?;
            if path.fact(&inside) != ConditionFact::AlwaysTrue { return None; }
            if let Some(value) = backing.complete_typed_array_view(path, base, extent, element, layout) {
                if let Some(projected) = self.select_observed_state(ty, &[(path.clone(), value, *observations)]) {
                    if !complete.contains(&projected.value) { complete.push(projected.value); }
                    continue;
                }
            }
            let length = Box::new(self.select_observed_state(&coordinate_type,
                &[(path.clone(), extent.value(), *observations)])?);
            let mut cells = Vec::new();
            for index in backing.report_cell_coordinates(path, base, layout.size) {
                let Some(within) = index.within_extent(path, extent) else { continue; };
                let possibly_absent = path.fact(&within) != ConditionFact::AlwaysTrue;
                for arrived in path.refine(&within, true) {
                    let Some(address) = base.index(&arrived, &index.value(), layout.size) else { continue; };
                    let (values, open) = backing.read_in_context(self, &arrived, &address, element, layout)
                        .unwrap_or_else(|| (Vec::new(), vec![arrived]));
                    let lanes = values.into_iter().map(|(row, value)| (row, Some(value)))
                        .chain(open.into_iter().map(|row| (row, None)));
                    for (row, value) in lanes {
                        let coordinate = self.select_observed_state(&coordinate_type,
                            &[(row.clone(), index.value(), *observations)])?;
                        let value = match value {
                            Some(value) => self.select_observed_state(element, &[(row, value, *observations)])?,
                            None => SelectedState { ty: element.clone(), value: SelectedValue::SymbolicValue },
                        };
                        let cell = SelectedSparseCell { coordinate, value, may_be_outside_view: possibly_absent };
                        if !cells.contains(&cell) { cells.push(cell); }
                    }
                }
            }
            let array = SelectedSparseObservations { length, basis: GeneratedArrayBasis::RawBacking, cells };
            if !selected.contains(&array) { selected.push(array); }
        }
        if !selected.is_empty() { complete.push(SelectedValue::PartiallyObservedSparseArray(selected)); }
        let value = match complete.len() {
            0 => return None,
            1 => complete.pop()?,
            _ => SelectedValue::ArrayChoices(complete),
        };
        Some(SelectedState { ty: ty.clone(), value })
    }

    fn project_sparse_cells(
        &mut self, array: &super::SparseArray, element: &SemanticType, path: &PathCondition,
        observations: Option<&PlaceObservations>, initial: &[super::InitialRead<'_>],
        stable_writes: BTreeMap<BigInt, &Value>,
    ) -> Option<Vec<SelectedSparseCell>> {
        use super::{CellContent, Relation};
        let mut coordinates: BTreeSet<_> = array.cells.writes().map(|(index, _)| index).collect();
        coordinates.extend(initial.iter().map(|read| read.index));
        // A definitely visible latest singleton before any uncertain write
        // is already a final cell. Do not reread its whole sparse history.
        let coordinate_type = SemanticType::Primitive(SemanticPrimitive::U64);
        let mut final_values = Vec::with_capacity(stable_writes.len());
        for (index, value) in &stable_writes {
            let coordinate = self.select_observed_state(&coordinate_type,
                &[(path.clone(), Value::Integer(Term::constant(index.clone())), observations)])?;
            let value = self.select_observed_state(element, &[(path.clone(), (*value).clone(), observations)])?;
            final_values.push(SelectedSparseCell { coordinate, value, may_be_outside_view: false });
        }
        for index in coordinates {
            if index.singleton(path).is_some_and(|index| stable_writes.contains_key(&index)) { continue; }
            let (arrivals, possibly_absent, can_read) = match index.within_extent(path, &array.extent) {
                Some(in_view) => (path.refine(&in_view, true), path.fact(&in_view) != ConditionFact::AlwaysTrue, true),
                None => (vec![path.clone()], true, false),
            };
            for arrival in arrivals {
                // Read from the final immutable snapshot. A candidate
                // supplied by an old write can now contain a later value.
                // Only the already observed memo is available; no new
                // symbolic memory choice is made to render an output.
                let contents = if can_read { array.cells.read_index(&arrival, index) }
                    else { vec![(arrival, CellContent::Unresolved)] };
                for (row, content) in contents {
                    let value = match content {
                        CellContent::Known(value) => Some(value),
                        CellContent::Unwritten { .. } => {
                            let mut available = initial.iter().filter(|read|
                                index.condition(&row, read.index, Relation::Eq).is_some_and(|same|
                                    row.fact(&same) == ConditionFact::AlwaysTrue)).map(|read| read.value);
                            let observed = available.next();
                            observed.filter(|value| available.all(|alternate|
                                row.same_observed_value(value, alternate))).cloned()
                        }
                        CellContent::Unresolved => None,
                    };
                    let coordinate = if can_read {
                        self.select_observed_state(&coordinate_type, &[(row.clone(), index.value(), observations)])?
                    } else {
                        SelectedState { ty: coordinate_type.clone(), value: SelectedValue::SymbolicValue }
                    };
                    let value = match value {
                        Some(value) => self.select_observed_state(element, &[(row, value, observations)])?,
                        None => SelectedState { ty: element.clone(), value: SelectedValue::SymbolicValue },
                    };
                    let selected = SelectedSparseCell { coordinate, value, may_be_outside_view: possibly_absent };
                    if !final_values.contains(&selected) { final_values.push(selected); }
                }
            }
        }
        Some(final_values)
    }

}

/// A lossless concrete compile-time observation, not a runtime identity or
/// public witness. Fields are in their canonical declaration/output order.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ConcreteCompileValue {
    pub ty: SemanticType,
    pub value: ConcreteCompileLiteral,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum ConcreteCompileLiteral {
    Unit,
    Null,
    Scalar(SemanticConstant),
    Record(Vec<(String, ConcreteCompileValue)>),
    Array(Vec<ConcreteCompileValue>),
    Variant { name: String, payload: Vec<ConcreteCompileValue> },
}

impl PreparedExecution<'_> {
    /// Recover one concrete tuple under a single actual path, preserving
    /// its correlation. Call once per prepared observation; there is no
    /// cross-product of individually possible values. A non-singleton lane
    /// is unclosed work, not a proof that no finite specialization exists.
    pub fn concrete_compile_tuple(
        &mut self, path: &PathCondition, values: impl IntoIterator<Item = (SemanticType, Value)>,
    ) -> Option<Vec<ConcreteCompileValue>> {
        values.into_iter().map(|(ty, value)|
            selected_concrete(self.select_state(&ty, &[(path.clone(), value)])?)
        ).collect()
    }
}

fn selected_concrete(state: SelectedState) -> Option<ConcreteCompileValue> {
    use ConcreteCompileLiteral as Literal;
    use SemanticConstant as Scalar;
    fn only<T>(values: Vec<T>) -> Option<T> {
        let [only]: [T; 1] = values.try_into().ok()?;
        Some(only)
    }
    let SelectedState { ty, value } = state;
    let value = match value {
        SelectedValue::Unit => Literal::Unit,
        SelectedValue::Boolean(ConditionFact::AlwaysTrue) => Literal::Scalar(Scalar::Boolean(true)),
        SelectedValue::Boolean(ConditionFact::AlwaysFalse) => Literal::Scalar(Scalar::Boolean(false)),
        SelectedValue::Boolean(ConditionFact::BothPossible) => return None,
        SelectedValue::Integer(intervals) => {
            let span = only(intervals)?;
            if span.low != span.high { return None; }
            Literal::Scalar(Scalar::Integer(span.low))
        }
        SelectedValue::ArtifactId(_) | SelectedValue::GlobalRegion | SelectedValue::IntegerProgressions { .. }
        | SelectedValue::IntegerObservations { .. } | SelectedValue::IntegerWithSquares { .. } => return None,
        SelectedValue::Text(values) => Literal::Scalar(Scalar::Utf8(only(values)?.into_bytes())),
        SelectedValue::Char(values) => Literal::Scalar(Scalar::Char(only(values)?)),
        SelectedValue::Float32(values) =>
            Literal::Scalar(Scalar::FloatBits(f64::from(f32::from_bits(only(values)?)).to_bits())),
        SelectedValue::Float64(values) => Literal::Scalar(Scalar::FloatBits(only(values)?)),
        SelectedValue::FiniteScalar { order, intervals } => {
            let span = only(intervals)?;
            if span.low != span.high { return None; }
            match order.value_at(u64::try_from(span.low).ok()?)? {
                Value::Char(ch) => Literal::Scalar(Scalar::Char(ch)),
                Value::Float32(bits) => Literal::Scalar(Scalar::FloatBits(f64::from(f32::from_bits(bits)).to_bits())),
                Value::Float64(bits) => Literal::Scalar(Scalar::FloatBits(bits)),
                _ => return None,
            }
        }
        SelectedValue::Record(fields) => Literal::Record(fields.into_iter().map(|(name, field)|
            Some((name, selected_concrete(field)?))).collect::<Option<_>>()?),
        SelectedValue::Array(elements) if matches!(&ty, SemanticType::Array { .. }) =>
            Literal::Array(elements.into_iter().map(selected_concrete).collect::<Option<_>>()?),
        SelectedValue::Array(_) | SelectedValue::ArrayAlternatives(_) | SelectedValue::GeneratedArray(_) | SelectedValue::ArrayChoices(_) => return None,
        SelectedValue::Enumeration(variants) => {
            let row = only(variants)?;
            Literal::Variant { name: row.name, payload: row.payload.into_iter().map(selected_concrete).collect::<Option<_>>()? }
        }
        SelectedValue::Pointer { null: true, address: false } => Literal::Null,
        // No runtime address/token becomes a compile-time identity.
        // A non-singleton IEEE image is diagnostic state, not a concrete
        // compile-argument value. Singleton paths were already projected to bits.
        SelectedValue::FloatProgressions { .. } | SelectedValue::WidenedF32 { .. } | SelectedValue::Pointer { .. }
        | SelectedValue::FloatRankImage { .. } | SelectedValue::VariableSparseArray(_)
        | SelectedValue::PartiallyObservedSparseArray(_) | SelectedValue::SymbolicValue => return None,
    };
    Some(ConcreteCompileValue { ty, value })
}


fn select_ranked(order: FiniteOrder, values: &[SelectionRow<'_>]) -> Option<SelectedValue> {
    let mut intervals = Vec::new();
    let mut strides = BTreeSet::new();
    let mut embedded_f32 = Vec::new();
    let mut representation_strides = BTreeSet::new();
    let mut symbolic_bounds = Vec::new();
    for (path, value, _) in values {
        if let Value::IntegerFloat(image) = value {
            if image.order() != order { return None; }
            let integer = image.integer();
            let step = exact_integer_step(integer);
            let paths = if image.negative_zero() {
                let is_zero = super::pure::integer_comparison(path, integer,
                    &Value::Integer(Term::constant(0)), super::Relation::Eq)?;
                if !path.refine(&is_zero, true).is_empty() {
                    let rank = BigInt::from(order.negative_zero_rank()?);
                    intervals.push(IntegerInterval { low: rank.clone(), high: rank });
                }
                path.refine(&is_zero, false)
            } else { vec![path.clone()] };
            for path in paths {
                let bounds = super::pure::integer_bounds(&path, integer)?;
                let (low, high) = (bounds.low?, bounds.high?);
                if low == high {
                    let (_, rank) = FiniteOrder::observe(&image.at(&low)?)?;
                    let rank = rank.exact_constant()?.clone();
                    intervals.push(IntegerInterval { low: rank.clone(), high: rank });
                } else {
                    strides.insert(IntegerProgression { low, high, step: step.as_ref()?.clone() });
                }
            }
        } else if let Value::RoundedIntegerFloat(image) = value {
            if image.order() != order { return None; }
            let (ranked, integral) = project_dense_rounded_image(image, path)?;
            if let Some(mut integral) = integral {
                if image.negative_zero() && integral.low <= BigInt::ZERO && integral.high >= BigInt::ZERO {
                    let zero = BigInt::from(order.negative_zero_rank()?);
                    intervals.push(IntegerInterval { low: zero.clone(), high: zero });
                    if integral.low < BigInt::ZERO {
                        strides.insert(IntegerProgression { low: integral.low.clone(), high: (-1).into(),
                            step: integral.step.clone() });
                    }
                    if integral.high > BigInt::ZERO {
                        integral.low = 1.into();
                        strides.insert(integral);
                    }
                } else {
                    strides.insert(integral);
                }
            }
            if image.lattice() == order {
                intervals.extend(ranked);
            } else {
                // Widening F32 to F64 does not fill in its extra ranks.
                // Preserve the original exponent-band strides instead.
                for interval in ranked { strides.extend(integral_float_bands(image.lattice(), &interval)?); }
            }
        } else if let Value::FloatProjection(image) = value {
            if image.order() != order { return None; }
            if let Some(bounds) = image.widened_f32_bounds(path) {
                embedded_f32.push(IntegerInterval { low: bounds.low?, high: bounds.high? });
                continue;
            }
            if image.needs_rank_strides() {
                for band in image.dyadic_rank_strides(path)? {
                    if band.stride == 1 {
                        intervals.push(IntegerInterval { low: band.first.into(), high: band.last.into() });
                    } else {
                        representation_strides.insert(IntegerProgression {
                            low: band.first.into(), high: band.last.into(), step: band.stride.into(),
                        });
                    }
                }
                continue;
            }
            if let Some((lattice, low, high)) = image.integral_round_lattice(path) {
                let (ranked, exact) = integral_rank_image(lattice, low, high)?;
                if lattice == order { intervals.extend(ranked); } else { embedded_f32.extend(ranked); }
                strides.extend(exact);
                continue;
            }
            let (low, high) = image.rank_bounds(path)?;
            if low == high || image.has_contiguous_result_ranks() {
                intervals.push(IntegerInterval { low: low.into(), high: high.into() });
            } else {
                // A placeholder exposes only extrema of the selected
                // value, never the hidden operands or the internal path.
                // It makes no claim that all enclosed ranks are attainable.
                symbolic_bounds.push(IntegerInterval { low: low.into(), high: high.into() });
            }
        } else {
            let (actual, rank) = FiniteOrder::rank_expression(value)?;
            if actual != order { return None; }
            let bounds = super::pure::integer_bounds(path, &rank)?;
            intervals.push(IntegerInterval { low: bounds.low?, high: bounds.high? });
        }
    }
    let intervals = disjoint(intervals);
    if !representation_strides.is_empty() || !symbolic_bounds.is_empty() {
        return Some(SelectedValue::FloatRankImage { order, intervals,
            representation_strides: representation_strides.into_iter().collect(),
            integer_strides: strides.into_iter().collect(), f32_intervals: disjoint(embedded_f32),
            symbolic_bounds: disjoint(symbolic_bounds),
        });
    }
    if !embedded_f32.is_empty() {
        return Some(SelectedValue::WidenedF32 { f64_intervals: intervals,
            integer_strides: strides.into_iter().collect(), f32_intervals: disjoint(embedded_f32) });
    }
    Some(if strides.is_empty() { SelectedValue::FiniteScalar { order, intervals } }
        else { SelectedValue::FloatProgressions { order, intervals, strides: strides.into_iter().collect() } })
}

/// Integral rounding fixes every already-integral IEEE value and
/// fills every integer between its attained central endpoints. Keep
/// signed zeros as actual ranks, not an integer progression endpoint.
fn integral_rank_image(order: FiniteOrder, low: u64, high: u64)
    -> Option<(Vec<IntegerInterval>, Vec<IntegerProgression>)>
{
    let precision = match order { FiniteOrder::F32 => 24_u8, FiniteOrder::F64 => 53_u8,
        FiniteOrder::Char => return None };
    let limit = BigInt::from(1_u8) << precision;
    let rank = |n: BigInt| {
        let value = super::integer_float::float_from_integer(order, &n)?;
        let (_, rank) = FiniteOrder::observe(&value)?;
        u64::try_from(rank.exact_constant()?).ok()
    };
    let middle_low = rank(-&limit)?;
    let middle_high = rank(limit)?;
    let zero = order.negative_zero_rank()?;
    let minus_one = rank((-1).into())?;
    let plus_one = rank(1.into())?;
    let mut ranked = Vec::new();
    for (from, to) in [(low, high.min(middle_low - 1)), (low.max(zero), high.min(zero + 1)),
                       (low.max(middle_high + 1), high)] {
        if from <= to { ranked.push(IntegerInterval { low: from.into(), high: to.into() }); }
    }
    let integer_at = |rank| match order.value_at(rank)? {
        Value::Float32(bits) => Some(super::machine_scalar::trunc_integer(f64::from(f32::from_bits(bits)))),
        Value::Float64(bits) => Some(super::machine_scalar::trunc_integer(f64::from_bits(bits))),
        _ => None,
    };
    let mut exact = Vec::new();
    for (from, to) in [(low.max(middle_low), high.min(minus_one)),
                       (low.max(plus_one), high.min(middle_high))] {
        if from <= to { exact.push(IntegerProgression { low: integer_at(from)?, high: integer_at(to)?, step: 1.into() }); }
    }
    Some((ranked, exact))
}

/// A DBM covers a contiguous difference interval. Scaling a difference
/// or a monotone dense quotient instead exposes an arithmetic stride,
/// which remains observable after an exact conversion to float.
fn exact_integer_step(value: &Value) -> Option<BigInt> {
    Some(match value {
        Value::Integer(_) | Value::IntegerDifference(_) => BigInt::from(1),
        Value::ScaledInteger(value) => BigInt::from(value.scale.magnitude().clone()),
        Value::IntegerQuotient(value) => value.step().clone(),
        _ => return None,
    })
}

/// On a dense integer interval the exactly representable central
/// part is a numeric progression; outside it, each IEEE value is
/// itself an integer and all intermediate float ranks are attained.
fn project_dense_rounded_image(
    image: &super::RoundedIntegerFloat, path: &PathCondition,
) -> Option<(Vec<IntegerInterval>, Option<IntegerProgression>)> {
    let order = image.lattice();
    let integer = image.integer();
    let bounds = super::pure::integer_bounds(path, integer)?;
    let low = bounds.low?;
    let high = bounds.high?;
    if low != high && exact_integer_step(integer) != Some(BigInt::from(1)) { return None; }
    let digits = match order { FiniteOrder::F32 => 24_usize, FiniteOrder::F64 => 53, FiniteOrder::Char => return None };
    let central_max = BigInt::from(1) << digits;
    let central_min = -&central_max;
    let mut ranked = Vec::new();
    let mut append_ranked = |lo: BigInt, hi: BigInt| {
        if lo > hi { return Some(()); }
        let (_, low) = FiniteOrder::observe(&image.at_lattice(&lo)?)?;
        let (_, high) = FiniteOrder::observe(&image.at_lattice(&hi)?)?;
        ranked.push(IntegerInterval { low: low.exact_constant()?.clone(), high: high.exact_constant()?.clone() });
        Some(())
    };
    if low < central_min {
        append_ranked(low.clone(), high.clone().min(&central_min - 1_u8))?;
    }
    if high > central_max {
        append_ranked(low.clone().max(&central_max + 1_u8), high.clone())?;
    }
    let minimum = low.max(central_min);
    let maximum = high.min(central_max);
    let integral = (minimum <= maximum).then_some(IntegerProgression { low: minimum, high: maximum, step: BigInt::from(1) });
    Some((ranked, integral))
}

/// Each exponent band has a fixed dyadic step for its integral ranks.
fn integral_float_bands(order: FiniteOrder, interval: &IntegerInterval) -> Option<Vec<IntegerProgression>> {
    let mut start = u64::try_from(&interval.low).ok()?;
    let high = u64::try_from(&interval.high).ok()?;
    let (mask, sign, mantissa, bits, offset) = match order {
        FiniteOrder::F32 => (0xffff_ffff, 0x8000_0000, 0x007f_ffff, 23_u8, 150_u64),
        FiniteOrder::F64 => (u64::MAX, 0x8000_0000_0000_0000, 0x000f_ffff_ffff_ffff, 52_u8, 1075_u64),
        FiniteOrder::Char => return None,
    };
    let decode = |rank| match order.value_at(rank)? {
        Value::Float32(bits) => Some(u64::from(bits)),
        Value::Float64(bits) => Some(bits),
        _ => None,
    };
    let mut bands = Vec::new();
    while start <= high {
        let first = decode(start)?;
        let same_exponent_end = if first & sign == 0 { (first | mantissa) ^ sign }
            else { (!(first & !mantissa)) & mask };
        let end = high.min(same_exponent_end);
        let exponent = ((first & !sign) >> bits).checked_sub(offset)?;
        let integer = |rank| super::float_integer::integer(&order.value_at(rank)?);
        bands.push(IntegerProgression { low: integer(start)?, high: integer(end)?,
            step: BigInt::from(1_u8) << exponent });
        if end == high { break; }
        start = end + 1;
    }
    Some(bands)
}

fn project_float_integer(path: &PathCondition, image: &super::FloatIntegerProjection)
    -> Option<(Vec<IntegerInterval>, Vec<IntegerProgression>)>
{
    if let Some(super::IntegerBounds { low: Some(low), high: Some(high) }) = image.bounds(path) {
        if low == high { return Some((vec![IntegerInterval { low, high }], Vec::new())); }
    }
    if let Some(images) = image.embedded_bit_strides(path) {
        let mut intervals = Vec::new();
        let mut progressions = Vec::new();
        for (low, high, step) in images {
            if low == high || step == 1.into() { intervals.push(IntegerInterval { low, high }); }
            else { progressions.push(IntegerProgression { low, high, step }); }
        }
        return Some((intervals, progressions));
    }
    if let Some(bounds) = image.bit_interval(path) {
        return Some((vec![IntegerInterval { low: bounds.low?, high: bounds.high? }], Vec::new()));
    }
    if let Some(rounded) = image.rounded() {
        let order = rounded.lattice();
        let (ranks, integral) = project_dense_rounded_image(rounded, path)?;
        let mut bands = Vec::new();
        for interval in ranks { bands.extend(integral_float_bands(order, &interval)?); }
        let dense = integral.into_iter().map(|p| IntegerInterval { low: p.low, high: p.high }).collect();
        return Some((dense, bands));
    }
    if let Some((order, rank_bands)) = image.sparse_rank_bands(path) {
        let mut intervals = Vec::new();
        let mut progressions = Vec::new();
        let integer = |rank| super::float_integer::integer(&order.value_at(rank)?);
        for band in rank_bands {
            if band.stride == 1 {
                let (dense, sparse) = project_dense_truncation(order, band.first.into(), band.last.into())?;
                intervals.extend(dense);
                progressions.extend(sparse);
                continue;
            }
            // Within one subnormal-source significand band, the real
            // spacing is a positive power of two. Fractional spacing
            // cannot skip any integer; integral spacing preserves its
            // exact stride on either side of zero.
            let low = integer(band.first)?;
            let high = integer(band.last)?;
            let next = integer(band.first.checked_add(band.stride)?)?;
            let step = next - &low;
            if step > 1.into() {
                progressions.push(IntegerProgression { low, high, step });
            } else {
                intervals.push(IntegerInterval { low, high });
            }
        }
        return Some((intervals, progressions));
    }
    let (order, bounds) = image.ranked_bounds(path)?;
    project_dense_truncation(order, bounds.low?, bounds.high?)
}

fn project_dense_truncation(order: FiniteOrder, low: BigInt, high: BigInt)
    -> Option<(Vec<IntegerInterval>, Vec<IntegerProgression>)>
{
    let precision = match order { FiniteOrder::F32 => 24_u8, FiniteOrder::F64 => 53_u8,
        FiniteOrder::Char => return None };
    let limit = BigInt::from(1_u8) << precision;
    let rank_for = |integer: &BigInt| FiniteOrder::observe(&super::integer_float::float_from_integer(order, integer)?)
        .and_then(|(_, rank)| rank.exact_constant().cloned());
    let middle_low = rank_for(&(-&limit))?;
    let middle_high = rank_for(&limit)?;
    let mut bands = Vec::new();
    for (from, to) in [(low.clone(), high.clone().min(&middle_low - 1_u8)),
        (low.clone().max(&middle_high + 1_u8), high.clone())]
    {
        if from <= to { bands.extend(integral_float_bands(order, &IntegerInterval { low: from, high: to })?); }
    }
    let from = low.max(middle_low);
    let to = high.min(middle_high);
    let integer = |rank: BigInt| super::float_integer::integer(&order.value_at(u64::try_from(rank).ok()?)?);
    let dense = if from <= to { vec![IntegerInterval { low: integer(from)?, high: integer(to)? }] }
        else { vec![] };
    Some((dense, bands))
}

fn exact_float_cells<T: Ord>(
    values: &[SelectionRow<'_>], mut pick: impl FnMut(Value) -> Option<T>,
) -> Option<Vec<T>> {
    Some(values.iter().map(|(path, value, _)| pick(super::machine_scalar::exact_scalar(path, value)?))
        .collect::<Option<BTreeSet<_>>>()?.into_iter().collect())
}

fn unique<T: Ord>(values: &[SelectionRow<'_>], mut pick: impl FnMut(&Value) -> Option<T>) -> Option<Vec<T>> {
    Some(values.iter().map(|(_, value, _)| pick(value)).collect::<Option<BTreeSet<_>>>()?.into_iter().collect())
}

fn disjoint(mut values: Vec<IntegerInterval>) -> Vec<IntegerInterval> {
    values.sort_unstable_by(|a, b| a.low.cmp(&b.low).then(a.high.cmp(&b.high)));
    let mut result: Vec<IntegerInterval> = Vec::new();
    for value in values {
        if let Some(tail) = result.last_mut().filter(|tail| value.low <= &tail.high + 1) {
            if value.high > tail.high { tail.high = value.high; }
        } else {
            result.push(value);
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retain_holes_in_the_integer_projection_without_enumerating_points() {
        let interval = |low: i32, high: i32| IntegerInterval { low: low.into(), high: high.into() };
        assert_eq!(disjoint(vec![interval(3, 5), interval(-1, 1), interval(15, 16), interval(6, 8)]),
            [interval(-1, 1), interval(3, 8), interval(15, 16)]);
    }
}
