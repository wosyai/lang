use super::*;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticClosureSite {
    LocalFunction { block: usize, item: usize },
    Literal { occurrence: usize },
}

/// A closure query resolves an exact chain of constructions in a snapshot.
/// The positions are addresses within that snapshot, not stable identities.
pub struct SemanticClosure<'a> {
    pub site: SemanticClosureSite,
    pub provenance: ByteSpan,
    pub(super) body: &'a reference::FunctionCallSites,
    pub(super) symbols: &'a SemanticModuleIndex,
    pub(super) project: &'a ScalarProject,
}

pub struct SemanticCapture<'a> {
    pub name: &'a str,
    pub ty: &'a ScalarType,
    /// The binding is selected once during Prepare. Location is only used
    /// here to expose provenance and resolve a nominal module binding.
    pub provenance: &'a ReferenceBindingId,
    pub symbol: Option<&'a SemanticSymbolId>,
}

impl<'a> SemanticClosure<'a> {
    pub fn flow(&self) -> SemanticFlow {
        callable_flow(self.body)
    }

    pub fn occurrences(&self) -> impl Iterator<Item = SemanticOccurrence<'a>> + '_ {
        callable_occurrences(self.body, self.symbols, self.project)
    }

    pub fn captures(&self) -> impl Iterator<Item = SemanticCapture<'a>> + '_ {
        self.body.semantic_captures().iter().map(|cell| SemanticCapture {
            name: &cell.declared_name,
            ty: &cell.ty,
            provenance: &cell.identity,
            symbol: matches!(cell.identity.kind, ReferenceBindingKind::ModuleStorage)
                .then(|| self.symbols.symbol(self.project, &cell.identity.source, cell.identity.declaration_span)).flatten(),
        })
    }

    pub fn closure(&self, site: SemanticClosureSite) -> SemanticLookup<Self> {
        callable_closure(self.body, self.symbols, self.project, site)
    }
}

pub(super) fn site_span(
    structure: &reference::OccurrenceStructure,
    occurrences: &[reference::OccurrenceMetadata],
    site: SemanticClosureSite,
) -> Option<ByteSpan> {
    match site {
        SemanticClosureSite::LocalFunction { block, item } =>
            structure.blocks.get(block)?.items.iter().find_map(|row| {
                let control::BlockItemKind::ClosureConstruction { span } = row.kind else { return None; };
                (row.position == item).then_some(span)
            }),
        SemanticClosureSite::Literal { occurrence } => {
            let row = occurrences.get(occurrence)?;
            (row.operation == SemanticOperation::ConstructCallable).then_some(row.span)
        }
    }
}

pub(super) fn callable_closure<'a>(
    parent: &'a reference::FunctionCallSites, symbols: &'a SemanticModuleIndex,
    project: &'a ScalarProject, site: SemanticClosureSite,
) -> SemanticLookup<SemanticClosure<'a>> {
    let Some(provenance) = site_span(&parent.structure, &parent.occurrences, site) else {
        return SemanticLookup::Absent;
    };
    let Some(body) = parent.lexical_descendant(&[provenance]) else {
        return SemanticLookup::Unavailable;
    };
    SemanticLookup::Found(SemanticClosure { site, provenance, body, symbols, project })
}

pub(super) fn initializer_closure<'a>(
    root: &SemanticInitialization<'a>, site: SemanticClosureSite,
) -> SemanticLookup<SemanticClosure<'a>> {
    let Some(provenance) = site_span(&root.topology.structure, &root.topology.occurrences, site) else {
        return SemanticLookup::Absent;
    };
    let Some(body) = root.region.lexical_call_sites(&[provenance]) else {
        return SemanticLookup::Unavailable;
    };
    SemanticLookup::Found(SemanticClosure { site, provenance, body, symbols: root.symbols, project: root.project })
}
