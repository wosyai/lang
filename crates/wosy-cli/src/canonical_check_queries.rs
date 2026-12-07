//! The evaluator owns Check query identity and bytes. The companion only
//! verifies the exchange and interns the exact immutable dependency graph.
use std::{collections::BTreeMap, io::{BufRead, Write}};
use serde::{Deserialize, Serialize};
use wosy_daemon::{CanonicalCheckQuery, SourceStorageWorker};
use wosy_protocol::{NodeId, canonical_check_value::ScalarFact};
use super::canonical_check_owner::{read, send, Result};

#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(deny_unknown_fields)]
struct Query {
    id: [u8; 32],
    dependencies: Vec<Dependency>,
}

#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(untagged)]
enum Dependency {
    Proof([u8; 32]),
    Value(ValueDependency),
}

#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(deny_unknown_fields)]
struct ValueDependency {
    // Must be a producer already accepted by this exact evaluator session.
    // A standalone stored fact or arbitrary precomputed hash is not authority.
    scalar_fact_of: [u8; 32],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ConfirmedQuery {
    proof: NodeId,
    scalar_fact: Option<NodeId>,
}

impl Dependency {
    fn confirmed(&self, queries: &BTreeMap<[u8; 32], ConfirmedQuery>) -> Result<NodeId> {
        match self {
            Self::Proof(id) => Ok(queries.get(id).ok_or("Check query references an unconfirmed dependency")?.proof),
            Self::Value(value) => Ok(queries.get(&value.scalar_fact_of)
                .ok_or("Check query references an unconfirmed scalar producer")?
                .scalar_fact.ok_or("confirmed Check producer has no exact scalar fact")?),
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    Load { query: Query },
    Restore { query: Query },
    Save { query: Query, proof: Vec<u8>, #[serde(default)] scalar_fact: Option<ScalarFact> },
    Done,
}

#[derive(Serialize)]
#[serde(tag = "op", rename_all = "snake_case")]
enum Reply {
    Loaded { proof: Option<Vec<u8>> },
    Recorded,
    Committed,
}

pub(super) async fn exchange(
    storage: &SourceStorageWorker, epoch: NodeId, r: &mut impl BufRead, w: &mut impl Write,
) -> Result<()> {
    // An offered proof is not evidence of reuse. Only the provider's
    // Restore after decoding it makes its result available to dependents.
    let mut offered = BTreeMap::new();
    let mut confirmed = BTreeMap::new();
    loop {
        let request: Request = read(r)?;
        let canonical_query = |query: &Query| -> Result<CanonicalCheckQuery> {
            let dependencies = query.dependencies.iter().map(|dependency| {
                dependency.confirmed(&confirmed)
            }).collect::<Result<Vec<_>>>()?;
            Ok(CanonicalCheckQuery { epoch, input: NodeId(query.id), dependencies })
        };
        match request {
            Request::Load { query } => {
                let result = storage.load_canonical_check_query(canonical_query(&query)?).await?;
                let proof = match result {
                    Some(result) => {
                        offered.insert(query, ConfirmedQuery { proof: result.node, scalar_fact: result.scalar_fact });
                        Some(result.proof)
                    }
                    None => None,
                };
                send(w, &Reply::Loaded { proof })?;
            }
            Request::Restore { query } => {
                let _ = canonical_query(&query)?;
                let node = offered.remove(&query).ok_or("Check evaluator reported a restore without a matching offer")?;
                confirm(&mut confirmed, query.id, node)?;
                send(w, &Reply::Recorded)?;
            }
            Request::Save { query, proof, scalar_fact } => {
                let (proof, scalar_fact) = storage.save_canonical_check_query_with_fact(canonical_query(&query)?, proof, scalar_fact).await?;
                let node = ConfirmedQuery { proof, scalar_fact };
                offered.remove(&query);
                confirm(&mut confirmed, query.id, node)?;
                send(w, &Reply::Recorded)?;
            }
            Request::Done => return send(w, &Reply::Committed),
        }
    }
}

fn confirm(confirmed: &mut BTreeMap<[u8; 32], ConfirmedQuery>, key: [u8; 32], node: ConfirmedQuery) -> Result<()> {
    if let Some(previous) = confirmed.get(&key) {
        if *previous != node {
            return Err("Check evaluator reused a session query identity with different support".into());
        }
    } else {
        confirmed.insert(key, node);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_dependency_requires_current_confirmed_producer_not_merely_value() {
        let producer = [1; 32];
        let value = NodeId([2; 32]);
        let proof = NodeId([3; 32]);
        let request = Dependency::Value(ValueDependency { scalar_fact_of: producer });
        let mut confirmed = BTreeMap::new();
        assert!(request.confirmed(&confirmed).is_err());
        confirm(&mut confirmed, producer, ConfirmedQuery { proof, scalar_fact: None }).unwrap();
        assert!(request.confirmed(&confirmed).is_err());
        assert!(confirm(&mut confirmed, producer, ConfirmedQuery { proof, scalar_fact: Some(value) }).is_err());

        assert!(request.confirmed(&confirmed).is_err());

        let mut next_session = BTreeMap::new();
        confirm(&mut next_session, producer, ConfirmedQuery { proof, scalar_fact: Some(value) }).unwrap();
        assert_eq!(request.confirmed(&next_session).unwrap(), value);
        assert_eq!(Dependency::Proof(producer).confirmed(&next_session).unwrap(), proof);
        assert!(Dependency::Value(ValueDependency { scalar_fact_of: value.0 }).confirmed(&next_session).is_err());
    }
}
