//! Private reconciliation and verification of a single observed nominal inventory.

use super::RootProofReadFailure;
use super::super::{ActivationId, CallCompletion, EvaluationIds, ExecutionPartition, PreparedExecution};
use super::super::evaluate::DrainedLeafObservation;
use super::super::root_proof_inventory::{
    found, DirectRootEvidence, InventoryUnknown, LocalChildEvidence, LocalDeclaration, LocalObligation,
};
use crate::proof_kernel::VerifiedDerivation;
use crate::scalar::proof::SemanticProofAttachment;
use crate::{PreparedProofFailure, PreparedProofInstance, SemanticInstanceId, SemanticModuleId};
use std::collections::BTreeSet;
use std::convert::Infallible;

type ProofOutcome = Result<Option<VerifiedDerivation<Infallible>>, PreparedProofFailure<RootProofReadFailure>>;

// Neither a reconciled population nor an individual row crosses the module boundary.
trait LeafRequest {
    type Output;
    fn consume<'p>(self, eval: &mut PreparedExecution<'p>, leaf: &DrainedLeafObservation<'_>,
        population: Vec<IndexedDeclaration<'p>>, ids: &mut EvaluationIds) -> Self::Output;
}

struct All;

impl LeafRequest for All {
    type Output = LocalChildEvidence;
    fn consume<'p>(self, eval: &mut PreparedExecution<'p>, leaf: &DrainedLeafObservation<'_>,
        population: Vec<IndexedDeclaration<'p>>, ids: &mut EvaluationIds) -> Self::Output {
        let instance = leaf.instance();
        let declarations = eval.local_declarations(instance, LocalSite::Child(leaf), population, ids);
        let (done, call) = (leaf.completion(), leaf.observation());
        LocalChildEvidence { activation: done.activation.clone(), observation: done.observation,
            caller: call.caller.clone(), site: call.site, selector: call.selector.clone(),
            instance: instance.clone(), declarations }
    }
}

struct One<'a>(&'a PreparedProofInstance);

impl LeafRequest for One<'_> {
    type Output = ProofOutcome;
    fn consume<'p>(self, eval: &mut PreparedExecution<'p>, leaf: &DrainedLeafObservation<'_>,
        population: Vec<IndexedDeclaration<'p>>, ids: &mut EvaluationIds) -> Self::Output {
        let mut matching = population.iter().filter(|row| row.owns(self.0, leaf.instance(), eval.prepared));
        let row = matching.next().ok_or(PreparedProofFailure::NotPrepared)?;
        if matching.next().is_some() { return Err(PreparedProofFailure::NotPrepared); }
        eval.verify_indexed_leaf(leaf, row, self.0, ids)
    }
}

struct IndexedDeclaration<'p> {
    ordinal: usize,
    declaration: &'p crate::ProofDeclaration,
    selector: &'p crate::PreparedProofSelector,
}

impl IndexedDeclaration<'_> {
    fn owns(&self, owner: &crate::PreparedProofInstance, instance: &SemanticInstanceId,
        prepared: &crate::PreparedScalarProject) -> bool {
        owner.matches_prepared(prepared) && self.selector.external.is_none()
            && owner.source == self.declaration.source && owner.proof == self.declaration.name
            && owner.module == SemanticModuleId::from(&self.declaration.source)
            && owner.binding().instance.as_ref() == Some(instance)
            && owner.binding().module == self.selector.module && owner.binding().member == self.selector.member
            && owner.binding().external.is_none()
    }
}

enum LocalSite<'a,'c> {
    Root(&'a ExecutionPartition, &'a ActivationId),
    Child(&'a DrainedLeafObservation<'c>),
}

impl<'p> PreparedExecution<'p> {
    pub(in crate::scalar::symbolic) fn direct_root_evidence(&mut self, part: &ExecutionPartition, ids: &mut EvaluationIds)
        -> Result<DirectRootEvidence, InventoryUnknown>
    {
        let prepared = self.prepared;
        if !self.is_check_policy_scope() || !part.matches_prepared(prepared) || !part.has_direct_check_purpose() {
            return Err(InventoryUnknown::WrongScope);
        }
        let root = part.root_call.as_ref().ok_or(InventoryUnknown::UnsupportedRoot)?;
        if !ids.owns_activation(root.activation.id()) { return Err(InventoryUnknown::WrongScope); }
        if root.selector.is_some() { return Err(InventoryUnknown::UnsupportedRoot); }
        let instance = root.activation.target.nominal().ok_or(InventoryUnknown::UnsupportedRoot)?;
        let population = self.nominal_declarations(instance)?;
        let declarations = self.local_declarations(instance, LocalSite::Root(part, root.activation.id()), population, ids);
        Ok(DirectRootEvidence { activation: root.activation.id().clone(), instance: instance.clone(), declarations })
    }

    pub(in crate::scalar::symbolic) fn drained_leaf_evidence(
        &mut self, part: &ExecutionPartition, done: &CallCompletion, ids: &mut EvaluationIds,
    ) -> Result<LocalChildEvidence, InventoryUnknown> {
        self.observe_leaf(part, done, ids, All).ok_or(InventoryUnknown::UnsupportedChild)?
    }

    pub(in crate::scalar::symbolic) fn verify_drained_leaf_proof(
        &mut self, part: &ExecutionPartition, done: &CallCompletion,
        owner: &PreparedProofInstance, ids: &mut EvaluationIds,
    ) -> ProofOutcome {
        self.observe_leaf(part, done, ids, One(owner))
            .ok_or(PreparedProofFailure::OpenSymbolicPartition)?
            .map_err(|_| PreparedProofFailure::NotPrepared)?
    }

    fn observe_leaf<Q: LeafRequest>(
        &mut self, part: &ExecutionPartition, done: &CallCompletion, ids: &mut EvaluationIds, request: Q,
    ) -> Option<Result<Q::Output, InventoryUnknown>> {
        self.with_drained_leaf(part, done, ids, |eval, leaf, ids| {
            let population = eval.nominal_declarations(leaf.instance())?;
            Ok(request.consume(eval, leaf, population, ids))
        })
    }

    fn nominal_declarations(&mut self, instance: &SemanticInstanceId)
        -> Result<Vec<IndexedDeclaration<'p>>, InventoryUnknown> {
        let prepared = self.prepared;
        let member = &instance.template.function;
        if prepared.check_integer_policies().and_then(|scope| scope.lookup(&member.module)).is_some() {
            return Err(InventoryUnknown::Companion);
        }
        let module = found(prepared.semantic_modules().module(prepared.project(), &member.module))?;
        if prepared.is_runtime_policy_companion(&module.source) { return Err(InventoryUnknown::Companion); }
        if !found(self.callable_templates(member.clone()))?.contains(&instance.template)
            || instance.template.instance(instance.type_arguments.clone()).as_ref() != Some(instance)
        {
            return Err(InventoryUnknown::UnsupportedRoot);
        }
        let facts = found(self.proof_attachment_facts(member))?;
        let indexed = prepared.proof_attachments(&member.module, &member.name);
        // Only a successful tracked read for the exact existing member makes
        // a missing entry in Prepare's sparse index meaningful.
        let ordinals = match indexed.as_deref() {
            Some(rows) if rows.len() == facts.len() => rows,
            None if facts.is_empty() => &[],
            _ => return Err(InventoryUnknown::InconsistentIndex),
        };
        let mut result = Vec::with_capacity(facts.len());
        let mut seen = BTreeSet::new();
        for (&ordinal, fact) in ordinals.iter().zip(&facts) {
            let declaration = prepared.proof_declarations().get(ordinal).ok_or(InventoryUnknown::InconsistentIndex)?;
            let selector = prepared.proof_binding_selector(ordinal).ok_or(InventoryUnknown::InconsistentIndex)?;
            if selector.module != module.source || selector.member != member.name || !seen.insert(ordinal)
                || SemanticProofAttachment::from_prepared(declaration, selector) != *fact
            {
                return Err(InventoryUnknown::InconsistentIndex);
            }
            result.push(IndexedDeclaration { ordinal, declaration, selector });
        }
        Ok(result)
    }

    fn local_declarations(&mut self, instance: &SemanticInstanceId, site: LocalSite<'_, '_>,
        population: Vec<IndexedDeclaration<'p>>, ids: &mut EvaluationIds) -> Vec<LocalDeclaration> {
        let prepared = self.prepared;
        let mut declarations = Vec::with_capacity(population.len());
        for row in population {
            let ordinal = row.ordinal;
            let declaration = row.declaration;
            let outcome = if row.selector.external.is_some() {
                LocalObligation::UnsupportedOwner
            } else {
                let owner = match &site {
                    LocalSite::Root(..) => prepared.root_proof_instance(ordinal, instance),
                    LocalSite::Child(..) => prepared.materialize_proof_instance(ordinal, instance),
                };
                match owner {
                    Err(reason) => LocalObligation::MaterializationPending(reason),
                    Ok(owner) if row.owns(&owner, instance, prepared) => {
                        let result = match &site {
                            LocalSite::Root(part, id) => self.verify_direct_root_proof(part, &owner, id, ids),
                            LocalSite::Child(leaf) => self.verify_indexed_leaf(leaf, &row, &owner, ids),
                        };
                        match result {
                            Ok(Some(proof)) => LocalObligation::Verified(proof),
                            Ok(None) => LocalObligation::NoApplicableReturn,
                            Err(reason) => LocalObligation::Pending(reason),
                        }
                    }
                    Ok(_) => LocalObligation::UnsupportedOwner,
                }
            };
            declarations.push(LocalDeclaration {
                ordinal, source: declaration.source.clone(), name: declaration.name.clone(), outcome,
            });
        }
        declarations
    }

    fn verify_indexed_leaf(&mut self, leaf: &DrainedLeafObservation<'_>,
        row: &IndexedDeclaration<'_>, owner: &PreparedProofInstance, ids: &mut EvaluationIds,
    ) -> ProofOutcome {
        use PreparedProofFailure as Failure;
        let done = leaf.completion();
        let execution = leaf.execution();
        if !ids.owns_activation(&done.activation) || !execution.matches_prepared(self.prepared)
            || !self.is_check_policy_scope() || !row.owns(owner, leaf.instance(), self.prepared) {
            return Err(Failure::NotPrepared);
        }
        self.verify_direct_rows(execution, owner, &done.activation, Some(leaf.observation()),
            done.return_rows.iter().map(|&index| (index, execution.call_returns[index].path.clone())), ids)
    }
}
