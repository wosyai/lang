//! Canonical bytes of a produced primitive fact, independent of its producer.
//! This record alone does not assert that a particular source cell held it.
use super::{Kind, Node, NodeId};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum ScalarFact {
    Bool(bool),
    Signed { width: u8, #[serde(with = "exact_bits")] bits: u128 },
    Unsigned { width: u8, #[serde(with = "exact_bits")] bits: u128 },
    F32(u32),
    F64(u64),
}

impl ScalarFact {
    pub fn node(self, epoch: NodeId) -> Option<Node> {
        let mut data = epoch.0.to_vec();
        match self {
            Self::Bool(bit) => data.extend([0, u8::from(bit)]),
            Self::Signed { width, bits } | Self::Unsigned { width, bits } => {
                let bytes = integer_length(width)?;
                let tag = u8::from(matches!(self, Self::Unsigned { .. })) + 1;
                let payload = bits.to_le_bytes();
                if payload[bytes..].iter().any(|byte| *byte != 0) { return None; }
                data.extend([tag, width]);
                data.extend(&payload[..bytes]);
            }
            Self::F32(bits) => { data.push(3); data.extend(bits.to_le_bytes()); },
            Self::F64(bits) => { data.push(4); data.extend(bits.to_le_bytes()); },
        };
        Some(Node { kind: Kind::SemanticCheckScalarFact, data, children: Vec::new() })
    }

    pub fn decode(node: &Node) -> Option<(NodeId, Self)> {
        if node.kind != Kind::SemanticCheckScalarFact || !node.children.is_empty() { return None; }
        let (epoch, payload) = node.data.split_at_checked(32)?;
        let epoch = NodeId(epoch.try_into().ok()?);
        let fact = match payload {
            [0, bit @ (0 | 1)] => Self::Bool(*bit != 0),
            [tag @ (1 | 2), width, value @ ..] if integer_length(*width)? == value.len() => {
                let mut bits = [0; 16];
                bits[..value.len()].copy_from_slice(value);
                let bits = u128::from_le_bytes(bits);
                if *tag == 1 { Self::Signed { width: *width, bits } }
                else { Self::Unsigned { width: *width, bits } }
            }
            [3, value @ ..] => Self::F32(u32::from_le_bytes(value.try_into().ok()?)),
            [4, value @ ..] => Self::F64(u64::from_le_bytes(value.try_into().ok()?)),
            _ => return None,
        };
        Some((epoch, fact))
    }
}

mod exact_bits {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    pub fn serialize<S: Serializer>(bits: &u128, serializer: S) -> Result<S::Ok, S::Error> {
        bits.to_le_bytes().serialize(serializer)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(deserializer: D) -> Result<u128, D::Error> {
        <[u8; 16]>::deserialize(deserializer).map(u128::from_le_bytes)
    }
}

fn integer_length(width: u8) -> Option<usize> {
    matches!(width, 8 | 16 | 32 | 64 | 128).then_some(usize::from(width) / 8)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_values_intern_only_with_exact_type_and_epoch() {
        let epoch = NodeId([1; 32]);
        let facts = [
            ScalarFact::Bool(false),
            ScalarFact::Unsigned { width: 8, bits: 0 },
            ScalarFact::Signed { width: 8, bits: 0 },
            ScalarFact::Signed { width: 32, bits: 0 },
            ScalarFact::Signed { width: 128, bits: 0 },
            ScalarFact::F32(0u32),
            ScalarFact::F32((-0.0f32).to_bits()),
            ScalarFact::F64(0u64),
            ScalarFact::F64((-0.0f64).to_bits()),
            ScalarFact::Signed { width: 8, bits: 255 },
            ScalarFact::Signed { width: 128, bits: u128::MAX },
        ];
        let identifiers: std::collections::BTreeSet<_> = facts.iter().map(|fact| {
            let node = fact.node(epoch).unwrap();
            let bytes = node.encode();
            let again = Node::decode(&bytes).unwrap();
            assert_eq!(ScalarFact::decode(&again), Some((epoch, *fact)));
            let id = Node::id(&bytes);
            assert_ne!(Node::id(&fact.node(NodeId([2; 32])).unwrap().encode()), id);
            id
        }).collect();
        assert_eq!(identifiers.len(), facts.len());
        assert!(ScalarFact::Signed { width: 8, bits: 256 }.node(epoch).is_none());
        assert!(ScalarFact::Unsigned { width: 12, bits: 5 }.node(epoch).is_none());
        let mut wrong = ScalarFact::Bool(false).node(epoch).unwrap();
        wrong.data[33] = 2;
        assert!(ScalarFact::decode(&wrong).is_none());
        let mut wrong = ScalarFact::F32(0).node(epoch).unwrap();
        wrong.children.push(epoch);
        assert!(ScalarFact::decode(&wrong).is_none());
    }
}
