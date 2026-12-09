use super::*;

pub struct SemanticInitializationSnapshot<'a> {
    live: SemanticInitialization<'a>,
    current: SemanticRevision,
    birth: SemanticRevision,
}

impl<'a> SemanticInitialization<'a> {
    /// Keep initialization identity through an observed graph transition when
    /// the initializer source and its prepared occurrence correspondence are
    /// unchanged. A package edit may still change its dependency facts.
    pub fn snapshot(
        &self, current: SemanticRevision, previous: Option<&SemanticInitializationSnapshot<'_>>,
    ) -> SemanticInitializationSnapshot<'a> {
        let same = previous.filter(|old| {
            current.follows(&old.current)
                && self.module == old.live.module
                && self.region.source == old.live.region.source
                && self.topology.structure.edges == old.live.topology.structure.edges
                && self.topology.occurrences.iter().map(|row| (row.role, row.operation)).eq(
                    old.live.topology.occurrences.iter().map(|row| (row.role, row.operation))
                )
        });
        let birth = same.map_or_else(|| current.clone(), |old| old.birth.clone());
        SemanticInitializationSnapshot {
            live: SemanticInitialization {
                module: self.module.clone(), region: self.region, topology: self.topology,
                symbols: self.symbols, project: self.project,
            },
            current,
            birth,
        }
    }
}

impl<'a> SemanticInitializationSnapshot<'a> {
    pub fn occurrence_id(&self, ordinal: usize) -> Option<SemanticOccurrenceId> {
        self.live.topology.occurrences.get(ordinal).map(|_| SemanticOccurrenceId {
            owner: SemanticExecutionId::Initialization(self.live.module.clone()),
            birth_revision: self.birth.clone(),
            birth_ordinal: ordinal,
        })
    }

    pub fn place_id(&self, ordinal: usize) -> Option<SemanticOccurrenceId> {
        self.live.topology.occurrences.get(ordinal).filter(|row|
            row.role == reference::OccurrenceRole::Place)?;
        self.occurrence_id(ordinal)
    }

    pub fn closure(&self, site: SemanticClosureSite) -> SemanticLookup<SemanticClosureSnapshot<'a>> {
        self.live.closure(site).map(|live| {
            SemanticClosureSnapshot {
                live,
                anchor: SemanticClosureIdentity {
                    owner: SemanticClosureOwner::Initialization(self.live.module.clone()),
                    birth_revision: self.birth.clone(),
                    path: vec![site],
                },
            }
        })
    }
}

pub struct SemanticClosureSnapshot<'a> {
    live: SemanticClosure<'a>,
    anchor: SemanticClosureIdentity,
}

impl<'a> SemanticClosureSnapshot<'a> {
    pub fn live(&self) -> &SemanticClosure<'a> { &self.live }
    pub fn identity(&self) -> &SemanticClosureIdentity { &self.anchor }

    pub fn occurrence_id(&self, ordinal: usize) -> Option<SemanticOccurrenceId> {
        self.live.body.occurrences.get(ordinal).map(|_| SemanticOccurrenceId {
            owner: SemanticExecutionId::Closure(self.anchor.clone()),
            birth_revision: self.anchor.birth_revision.clone(), birth_ordinal: ordinal,
        })
    }

    pub fn place_id(&self, ordinal: usize) -> Option<SemanticOccurrenceId> {
        self.live.body.occurrences.get(ordinal).filter(|row|
            row.role == reference::OccurrenceRole::Place)?;
        self.occurrence_id(ordinal)
    }

    pub fn closure(&self, site: SemanticClosureSite) -> SemanticLookup<Self> {
        self.live.closure(site).map(|live| {
            let mut anchor = self.anchor.clone();
            anchor.path.push(site);
            Self { live, anchor }
        })
    }
}

impl<'a> SemanticBodySnapshot<'a> {
    pub fn closure(
        &self, site: SemanticClosureSite,
    ) -> SemanticLookup<SemanticClosureSnapshot<'a>> {
        let Some(anchor) = self.closure_id(site) else { return SemanticLookup::Absent; };
        lexical::callable_closure(self.prepared, self.symbols, self.project, site)
            .map(|live| SemanticClosureSnapshot { live, anchor })
    }
}
