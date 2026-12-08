//! Durable memos for a single typed, effect-free evaluation. The project walk,
//! its writes, branch ordering, requirements and authored diagnostics are never
//! loaded out of storage by this seam.
use super::{BigInt, BinaryOperator, ByteSpan, HashMap, InitializerValue, ObservedExactValue,
    QualifiedStartupReads, Rc, RefCell, ScalarTargetLayout, ScalarType, SourceIdentity,
    is_integer_type, integer_literal_fits_type};
use crate::scalar::checker_directive::{StartupIntegerOperand as Operand, StartupIntegerStep as Step};
use num_bigint::Sign;
use std::cell::Cell;

/// Trusted, compiler-owned cache storage. A load is an offer; only
/// `restored` means the checker accepted and consumed it.
pub trait ScalarCheckQueryStore {
    fn load(&self, query: [u8; 32], dependencies: &[[u8; 32]]) -> Option<Vec<u8>>;
    fn save(&self, query: [u8; 32], dependencies: &[[u8; 32]], bytes: &[u8]);
    fn restored(&self, _query: [u8; 32], _dependencies: &[[u8; 32]]) {}
    fn evaluated(&self, _query: [u8; 32], _dependencies: &[[u8; 32]]) {}
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ScalarCheckQueryWork {
    pub evaluated: usize,
    pub restored: usize,
}

pub(super) struct Session {
    store: Rc<dyn ScalarCheckQueryStore>,
    work: Cell<ScalarCheckQueryWork>,
    // Spans are used only to look up previously proven definitions in the
    // current preparation, never serialized or fed to the key.
    outputs: RefCell<HashMap<(String, String, String), HashMap<ByteSpan, ([u8;32], BigInt)>>>,
}

fn owner(source: &SourceIdentity) -> (String, String, String) {
    (source.project.clone(), source.package.clone(), source.path.clone())
}

impl Session {
    pub(super) fn new(store: Rc<dyn ScalarCheckQueryStore>) -> Self {
        Self { store, work: Cell::new(ScalarCheckQueryWork::default()), outputs: RefCell::new(HashMap::new()) }
    }

    pub(super) fn work(&self) -> ScalarCheckQueryWork { self.work.get() }

    pub(super) fn evaluate(
        &self, source: &SourceIdentity, layout: ScalarTargetLayout, name: &str, span: ByteSpan,
        ty: &ScalarType, tape: &[Step], storage: &HashMap<ByteSpan, InitializerValue<'_>>,
        reads: QualifiedStartupReads<'_, '_>, evaluate: impl FnOnce() -> Option<BigInt>,
    ) -> Option<BigInt> {
        let Some((key, dependencies)) = self.identity(source, layout, name, ty, tape, storage, reads)
            else { return evaluate(); };
        let mut work = self.work.get();
        let value = if let Some(value) = self.store.load(key, &dependencies)
            .and_then(|bytes| restore(key, ty, &bytes))
        {
            work.restored = work.restored.saturating_add(1);
            self.work.set(work);
            self.store.restored(key, &dependencies);
            value
        } else {
            work.evaluated = work.evaluated.saturating_add(1);
            self.work.set(work);
            self.store.evaluated(key, &dependencies);
            let value = evaluate()?;
            if let Some(bytes) = encode(key, ty, &value) {
                self.store.save(key, &dependencies, &bytes);
            } else {
                return Some(value);
            }
            value
        };
        self.outputs.borrow_mut().entry(owner(source)).or_default().insert(span, (key,value.clone()));
        Some(value)
    }

    fn identity(
        &self, source: &SourceIdentity, layout: ScalarTargetLayout, name: &str,
        ty: &ScalarType, tape: &[Step], storage: &HashMap<ByteSpan, InitializerValue<'_>>,
        reads: QualifiedStartupReads<'_, '_>,
    ) -> Option<([u8;32], Vec<[u8;32]>)> {
        let mut h = blake3::Hasher::new_derive_key("wosy.check.typed-startup-integer.v1");
        hash_owner(&mut h, source);
        string(&mut h, name);
        h.update(&layout.pointer_size.to_le_bytes());
        h.update(&layout.pointer_alignment.to_le_bytes());
        h.update(&[integer_type(ty)?]);
        h.update(&(tape.len() as u64).to_le_bytes());
        let outputs = self.outputs.borrow();
        let mut dependencies = Vec::new();
        for step in tape {
            let (op, ty) = match step {
                Step::Operand(ty, Operand::Literal(_)) => (1, ty),
                Step::Operand(ty, Operand::Storage(_)) => (2, ty),
                Step::Operand(ty, Operand::Qualified(_)) => (3, ty),
                Step::Operand(_, Operand::Lexical(_)) => return None,
                Step::Negate(ty) => (4, ty),
                Step::Complement(ty) => (5, ty),
                Step::Operation(ty, _) => (6, ty),
            };
            h.update(&[op, integer_type(ty)?]);
            let mut dependency = |source: &SourceIdentity, span, value: &BigInt| {
                if let Some((key, _)) = outputs.get(&owner(source)).and_then(|values| values.get(&span))
                    .filter(|(_, proven)| proven == value)
                { dependencies.push(*key); }
            };
            match step {
                Step::Operand(_, Operand::Literal(value)) => hash_value(&mut h, value),
                Step::Operand(_, Operand::Storage(span)) => {
                    let InitializerValue::Integer { ty: actual, value } = storage.get(span)? else { return None; };
                    if *actual != ty { return None; }
                    hash_value(&mut h, value.as_ref());
                    dependency(source, *span, value.as_ref());
                }
                Step::Operand(_, Operand::Qualified(slot)) => {
                    let ObservedExactValue::Integer(actual, value) = reads.observed(slot)? else { return None; };
                    if &actual != ty { return None; }
                    hash_owner(&mut h, &slot.declaration.source);
                    hash_value(&mut h, &value);
                    dependency(&slot.declaration.source, slot.declaration.range, &value);
                }
                Step::Operand(_, Operand::Lexical(_)) => return None,
                Step::Negate(_) | Step::Complement(_) => {}
                Step::Operation(_, operator) => { h.update(&[operator_code(operator)?]); }
            }
        }
        dependencies.sort_unstable();
        dependencies.dedup();
        h.update(&(dependencies.len() as u64).to_le_bytes());
        for dependency in &dependencies { h.update(dependency); }
        Some((*h.finalize().as_bytes(), dependencies))
    }
}

fn string(h: &mut blake3::Hasher, value: &str) {
    h.update(&(value.len() as u64).to_le_bytes());
    h.update(value.as_bytes());
}

fn hash_owner(h: &mut blake3::Hasher, source: &SourceIdentity) {
    string(h, &source.project);
    string(h, &source.package);
    string(h, &source.path);
    // The typed operation and its complete input context are authoritative.
    // Revisions and offsets would invalidate unrelated siblings.
}

fn hash_value(h: &mut blake3::Hasher, value: &BigInt) {
    let (sign, bytes) = value.to_bytes_le();
    h.update(&[sign_code(sign)]);
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(&bytes);
}

fn sign_code(sign: Sign) -> u8 {
    match sign { Sign::NoSign => 0, Sign::Plus => 1, Sign::Minus => 2 }
}

fn integer_type(ty: &ScalarType) -> Option<u8> {
    use ScalarType::*;
    Some(match ty {
        I8 => 1, I16 => 2, I32 => 3, I64 => 4, I128 => 5,
        U8 => 6, U16 => 7, U32 => 8, U64 => 9, U128 => 10,
        _ => return None,
    })
}

fn operator_code(op: &BinaryOperator) -> Option<u8> {
    use BinaryOperator::*;
    Some(match op {
        Add => 1, Subtract => 2, Multiply => 3, Divide => 4, Remainder => 5,
        BitAnd => 6, BitOr => 7, BitXor => 8, ShiftLeft => 9, ShiftRight => 10, BinaryOperator::IntegerMode(crate::scalar::IntegerArithmeticKind::Add, crate::scalar::IntegerArithmeticMode::Wrapping) => 11,
        _ => return None,
    })
}

const CHECKSUM_LEN: usize = 32;
const MAX_MAGNITUDE_LEN: usize = 16;
fn checksum(key: [u8; 32], payload: &[u8]) -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("wosy.check.typed-startup-integer.receipt.v1");
    h.update(&key);
    h.update(payload);
    h.finalize()
}
fn encode(key: [u8; 32], ty: &ScalarType, value: &BigInt) -> Option<Vec<u8>> {
    if !is_integer_type(ty) || !integer_literal_fits_type(value, ty) { return None; }
    let (sign, mut magnitude) = value.to_bytes_le();
    if sign == Sign::NoSign { magnitude.clear(); }
    if magnitude.len() > MAX_MAGNITUDE_LEN { return None; }
    let mut record = vec![integer_type(ty)?, sign_code(sign)];
    record.extend_from_slice(&magnitude);
    record.extend_from_slice(checksum(key, &record).as_bytes());
    Some(record)
}

fn restore(key: [u8; 32], ty: &ScalarType, record: &[u8]) -> Option<BigInt> {
    if !(2 + CHECKSUM_LEN ..= 2 + MAX_MAGNITUDE_LEN + CHECKSUM_LEN).contains(&record.len()) { return None; }
    let (payload, expected) = record.split_at(record.len() - CHECKSUM_LEN);
    if checksum(key, payload).as_bytes() != expected || payload[0] != integer_type(ty)? { return None; }
    let magnitude = &payload[2..];
    let sign = match (payload[1], magnitude.last()) {
        (0, None) => Sign::NoSign,
        (1, Some(last)) if *last != 0 => Sign::Plus,
        (2, Some(last)) if *last != 0 => Sign::Minus,
        _ => return None,
    };
    let value = BigInt::from_bytes_le(sign, magnitude);
    integer_literal_fits_type(&value, ty).then_some(value)
}
