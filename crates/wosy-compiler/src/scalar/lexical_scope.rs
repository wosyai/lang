use super::ScalarType;
use std::collections::BTreeMap;

/// One binding map per resolver traversal. Child scopes log only writes, including
/// repeated shadowing of the same name; unwinding restores the exact parent map.
pub(super) struct LexicalScope {
    bindings: BTreeMap<String, ScalarType>,
    undo: Vec<(String, Option<ScalarType>)>,
}

impl LexicalScope {
    pub(super) fn new(bindings: BTreeMap<String, ScalarType>) -> Self {
        Self { bindings, undo: Vec::new() }
    }
    pub(super) fn insert(&mut self, name: String, ty: ScalarType) {
        let previous = self.bindings.insert(name.clone(), ty);
        self.undo.push((name, previous));
    }
    pub(super) fn nested(&mut self, visit: impl FnOnce(&mut Self)) {
        let mark = self.undo.len();
        visit(self);
        while self.undo.len() > mark {
            let (name, previous) = self.undo.pop().expect("scope journal entry");
            if let Some(ty) = previous {
                self.bindings.insert(name, ty);
            } else {
                self.bindings.remove(&name);
            }
        }
    }
}

impl std::ops::Deref for LexicalScope {
    type Target = BTreeMap<String, ScalarType>;
    fn deref(&self) -> &Self::Target { &self.bindings }
}
