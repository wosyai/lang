//! The evaluator owns Check query identity and bytes. The companion only
//! verifies the exchange and interns the exact immutable dependency graph.
use std::{collections::BTreeMap, io::{BufRead, Write}};
use serde::{Deserialize, Serialize};
use wosy_daemon::{CanonicalCheckQuery, SourceStorageWorker};
use wosy_protocol::NodeId;
use super::canonical_check_owner::{read, send, Result};

#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(deny_unknown_fields)]
struct Query {
    id: [u8; 32],
    dependencies: Vec<[u8; 32]>,
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    Load { query: Query },
    Restore { query: Query },
    Save { query: Query, proof: Vec<u8> },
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
                confirmed.get(dependency).copied().ok_or("Check query references an unconfirmed dependency")
            }).collect::<std::result::Result<Vec<_>, _>>()?;
            Ok(CanonicalCheckQuery { epoch, input: NodeId(query.id), dependencies })
        };
        match request {
            Request::Load { query } => {
                let result = storage.load_canonical_check_query(canonical_query(&query)?).await?;
                let proof = match result {
                    Some(result) => {
                        offered.insert(query, result.node);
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
            Request::Save { query, proof } => {
                let node = storage.save_canonical_check_query(canonical_query(&query)?, proof).await?;
                offered.remove(&query);
                confirm(&mut confirmed, query.id, node)?;
                send(w, &Reply::Recorded)?;
            }
            Request::Done => return send(w, &Reply::Committed),
        }
    }
}

fn confirm(confirmed: &mut BTreeMap<[u8; 32], NodeId>, key: [u8; 32], node: NodeId) -> Result<()> {
    if let Some(previous) = confirmed.insert(key, node) {
        if previous != node {
            return Err("Check evaluator reused a session query identity with different support".into());
        }
    }
    Ok(())
}
