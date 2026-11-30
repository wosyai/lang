//! Canonical identities for observed compile-time results. Computing an
//! identity does not authenticate execution or admit it to a final snapshot.

use crate::NodeId;
use serde::Serialize;

pub use wosy_project::ComptimeScalarValue;

/// Type identity comes from the compiler's resolved type, not stdout syntax.
/// Child order is compiler field/index order, including for single-field types.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub enum ComptimeValue {
    Scalar(ComptimeScalarValue),
    Aggregate { resolved_type: NodeId, children: Vec<ComptimeValue> },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ComptimeWatchIdentity {
    /// Resolved package/project-relative watch identity, not just basename.
    pub input: NodeId,
    pub content: NodeId,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ComptimeInputs {
    pub fragment_ir: NodeId,
    pub function: NodeId,
    pub specialization: NodeId,
    pub concrete_values: Vec<ComptimeValue>,
    pub target: String,
    pub profile: String,
    pub compiler_image: NodeId,
    pub builder: NodeId,
    pub runner: NodeId,
    pub toolchain: NodeId,
    pub params: NodeId,
    pub permissions: NodeId,
    pub watches: Vec<ComptimeWatchIdentity>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComptimeKey { identity: NodeId, scope: NodeId }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComptimeResult {
    key: ComptimeKey,
    identity: NodeId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComptimeResultRoot(NodeId);

fn identify(domain: &str, value: &impl Serialize) -> Result<NodeId, serde_json::Error> {
    let bytes = serde_json::to_vec(value)?;
    let mut hash = blake3::Hasher::new_derive_key(domain);
    hash.update(&bytes);
    Ok(NodeId(*hash.finalize().as_bytes()))
}

impl ComptimeInputs {
    pub fn key(mut self) -> Result<ComptimeKey, ComptimeIdentityError> {
        self.watches.sort_unstable_by_key(|watch| watch.input);
        self.watches.dedup();
        if self.watches.windows(2).any(|pair| pair[0].input == pair[1].input) {
            return Err(ComptimeIdentityError::DuplicateWatch);
        }
        Ok(ComptimeKey {
            identity: identify("Wosy comptime inputs v1", &self)?,
            scope: identify("Wosy comptime target and profile v1", &(&self.target, &self.profile))?,
        })
    }
}

/// Compare reconstructed scalar evidence to the live expected key. A
/// persisted observation never issues a key or authorizes an evaluator hit.
pub fn verify_observed_artifact_scalar(
    record: &wosy_project::ObservedArtifactEvaluator, current_result: ComptimeResult,
    expected_fragment_ir: NodeId, expected_type: NodeId, expected_site: &str,
) -> Result<Option<ComptimeScalarValue>, ComptimeIdentityError> {
    let Some(observed) = &record.typed_scalar else { return Ok(None); };
    let expected_key = current_result.key;
    if record.result != current_result.identity().0 || record.key != expected_key.identity().0
        || record.fragment_ir != expected_fragment_ir.0
        || observed.site != expected_site || observed.resolved_type != expected_type.0
    {
        return Ok(None);
    }
    let result = expected_key.identify_result(expected_type, &ComptimeValue::Scalar(observed.value.clone()))?;
    Ok((result.identity().0 == record.result).then(|| observed.value.clone()))
}

impl ComptimeKey {
    pub fn identity(self) -> NodeId { self.identity }

    /// Canonical terminal encoding of a value, under one exact resolved
    /// compiler shape and specialization. Unlike nested serde syntax this
    /// is independent of aggregate nesting depth. Callers must obtain both
    /// digests from the same expected compiler plan and accepted terminal.
    pub fn identify_typed_stdout(
        self, resolved_shape: NodeId, canonical_stdout: NodeId,
    ) -> Result<ComptimeResult, ComptimeIdentityError> {
        let identity = identify("Wosy comptime typed stdout result v1",
            &(self.identity, resolved_shape, canonical_stdout))?;
        Ok(ComptimeResult { key: self, identity })
    }

    pub fn identify_result(self, resolved_type: NodeId, value: &ComptimeValue) -> Result<ComptimeResult, ComptimeIdentityError> {
        let identity = identify("Wosy comptime result v1", &(self.identity, resolved_type, value))?;
        Ok(ComptimeResult { key: self, identity })
    }
}

impl ComptimeResult {
    pub fn identity(self) -> NodeId { self.identity }
}

impl ComptimeResultRoot {
    /// Frozen set of actual evaluator observations for one prepared source
    /// revision. A conflicting result for one exact specialization is not
    /// silently selected by evaluation order.
    pub fn identify(
        prepared_source: NodeId, target: &str, profile: &str,
        results: impl IntoIterator<Item = ComptimeResult>,
    ) -> Result<Self, ComptimeIdentityError> {
        let members = checked_result_members(target, profile, results)?;
        Ok(Self(identify("Wosy comptime result root v1", &(prepared_source, target, profile, members))?))
    }

    /// Return the active root and the comparable member identity from
    /// the same single validated set. The latter is not a result root.
    pub fn identify_with_members(
        prepared_source: NodeId, target: &str, profile: &str,
        results: impl IntoIterator<Item = ComptimeResult>,
    ) -> Result<(Self, NodeId), ComptimeIdentityError> {
        let members = checked_result_members(target, profile, results)?;
        let root = Self(identify("Wosy comptime result root v1", &(prepared_source, target, profile, &members))?);
        let comparable = identify("Wosy comptime result members v1", &(target, profile, members))?;
        Ok((root, comparable))
    }

    /// Check internal consistency of a persisted, already-authenticated
    /// publication. This does not grant authority to execute or reuse tools.
    pub fn matches_observed_artifact(
        observation: &wosy_project::ArtifactComptimeObservation, target: &str, profile: &str,
    ) -> Result<bool, ComptimeIdentityError> {
        let mut members: Vec<_> = observation.observed_evaluators.iter()
            .map(|item| (NodeId(item.key), NodeId(item.result))).collect();
        members.sort_unstable();
        if members.is_empty() || members.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Ok(false);
        }
        let root = identify("Wosy comptime result root v1",
            &(NodeId(observation.source_root), target, profile, members))?;
        Ok(root.0 == observation.result_root)
    }

    pub fn identity(self) -> NodeId { self.0 }
}

fn checked_result_members(
    target: &str, profile: &str, results: impl IntoIterator<Item = ComptimeResult>,
) -> Result<Vec<(NodeId, NodeId)>, ComptimeIdentityError> {
    let scope = identify("Wosy comptime target and profile v1", &(target, profile))?;
    let mut members = Vec::new();
    for result in results {
        if result.key.scope != scope {
            return Err(ComptimeIdentityError::ForeignTargetOrProfile);
        }
        members.push((result.key.identity, result.identity));
    }
    members.sort_unstable();
    members.dedup();
    if members.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(ComptimeIdentityError::ConflictingResult);
    }
    Ok(members)
}

#[derive(Debug)]
pub enum ComptimeIdentityError {
    Encoding(serde_json::Error),
    DuplicateWatch,
    ConflictingResult,
    ForeignTargetOrProfile,
}

impl std::fmt::Display for ComptimeIdentityError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Encoding(error) => error.fmt(formatter),
            Self::DuplicateWatch => formatter.write_str("one comptime watch identity has conflicting content"),
            Self::ConflictingResult => formatter.write_str("one comptime specialization has conflicting values"),
            Self::ForeignTargetOrProfile => formatter.write_str("comptime result belongs to a different target or profile"),
        }
    }
}

impl std::error::Error for ComptimeIdentityError {}

impl From<serde_json::Error> for ComptimeIdentityError {
    fn from(error: serde_json::Error) -> Self { Self::Encoding(error) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(i: u8) -> NodeId { NodeId([i; 32]) }

    fn inputs() -> ComptimeInputs {
        ComptimeInputs {
            fragment_ir: id(1), function: id(2), specialization: id(3),
            concrete_values: vec![ComptimeValue::Scalar(ComptimeScalarValue::Bool(true))],
            target: "app".into(), profile: "release".into(), compiler_image: id(4),
            builder: id(5), runner: id(6), toolchain: id(7), params: id(8), permissions: id(9),
            watches: vec![
                ComptimeWatchIdentity { input: id(10), content: id(11) },
                ComptimeWatchIdentity { input: id(12), content: id(13) },
            ],
        }
    }

    #[test]
    fn exact_watch_and_tool_inputs_are_in_the_key() {
        let first = inputs().key().unwrap();
        let mut reordered = inputs();
        reordered.watches.reverse();
        reordered.watches.push(reordered.watches[0].clone());
        assert_eq!(first, reordered.key().unwrap());
        let mut changed = inputs();
        changed.watches[0].content = id(14);
        assert_ne!(first, changed.key().unwrap());
        let mut changed = inputs();
        changed.runner = id(14);
        assert_ne!(first, changed.key().unwrap());
        let mut conflict = inputs();
        conflict.watches.push(ComptimeWatchIdentity { input: id(10), content: id(14) });
        assert!(matches!(conflict.key(), Err(ComptimeIdentityError::DuplicateWatch)));
    }

    #[test]
    fn readback_requires_exact_fresh_evaluator_evidence() {
        let key = inputs().key().unwrap();
        let scalar = ComptimeScalarValue::Signed { width: 32, value: -19 };
        let result = key.identify_result(id(15), &ComptimeValue::Scalar(scalar.clone())).unwrap();
        let record = wosy_project::ObservedArtifactEvaluator {
            key: key.identity().0, result: result.identity().0, fragment_ir: id(1).0,
            module: id(19).0, terminal: id(20).0,
            typed_scalar: Some(wosy_project::ObservedArtifactTypedScalar {
                resolved_type: id(15).0, site: "select".into(), value: scalar.clone(),
            }),
        };
        let read = |record| verify_observed_artifact_scalar(record, result, id(1), id(15), "select").unwrap();
        let encoded = serde_json::to_vec(&record).unwrap();
        let persisted: wosy_project::ObservedArtifactEvaluator = serde_json::from_slice(&encoded).unwrap();
        assert_eq!(read(&persisted), Some(scalar));
        assert!(verify_observed_artifact_scalar(&record, result, id(2), id(15), "select").unwrap().is_none());
        assert!(verify_observed_artifact_scalar(&record, result, id(1), id(16), "select").unwrap().is_none());
        assert!(verify_observed_artifact_scalar(&record, result, id(1), id(15), "other").unwrap().is_none());
        let mut changed = record.clone();
        let value = ComptimeScalarValue::Unsigned { width: 32, value: 19 };
        changed.typed_scalar.as_mut().unwrap().value = value.clone();
        changed.result = key.identify_result(id(15), &ComptimeValue::Scalar(value)).unwrap().identity().0;
        assert!(read(&changed).is_none(), "even matching substituted digest needs current evidence");
        let mut changed = record.clone();
        changed.key = id(2).0;
        assert!(read(&changed).is_none());
        let mut legacy = record;
        legacy.typed_scalar = None;
        assert!(read(&legacy).is_none());
    }

    #[test]
    fn result_identity_preserves_aggregate_type_and_value() {
        let key = inputs().key().unwrap();
        let single = |value| ComptimeValue::Aggregate {
            resolved_type: id(15),
            children: vec![ComptimeValue::Scalar(ComptimeScalarValue::Signed { width: 32, value })],
        };
        let first = key.identify_result(id(15), &single(42)).unwrap();
        let changed = key.identify_result(id(15), &single(43)).unwrap();
        let retyped = key.identify_result(id(16), &single(42)).unwrap();
        assert_ne!(first, retyped);
        assert_ne!(first, changed);
        let root = |source, members| ComptimeResultRoot::identify(source, "app", "release", members);
        assert_ne!(root(id(18), vec![first]).unwrap(), root(id(19), vec![first]).unwrap());
        assert_eq!(root(id(18), vec![first]).unwrap(), root(id(18), vec![first, first]).unwrap());
        assert_ne!(root(id(18), vec![first]).unwrap(), root(id(18), vec![changed]).unwrap());
        assert!(matches!(root(id(18), vec![first, changed]), Err(ComptimeIdentityError::ConflictingResult)));
        assert!(matches!(ComptimeResultRoot::identify(id(18), "other", "release", [first]),
            Err(ComptimeIdentityError::ForeignTargetOrProfile)));
    }
}
