//! Symbolic execution over Semantic Prepare. These types represent facts in a
//! single analysis state; they carry no build, proof or persistence verdict.

mod integer;

pub use integer::{Difference, IntegerBounds, IntegerSpace, Relation, Term, Variable};

mod condition;

pub use condition::{BooleanInput, Condition, ConditionFact, PathCondition};

mod prepared;

pub use prepared::{ObservedOperation, PreparedExecution};

mod requirement;

pub use requirement::{ArrivingCondition, Contract, ContractPaths};

mod typed_integer;

pub use typed_integer::IntegerType;

mod extent;

pub use extent::{ArrayExtents, ArrayInstance, Extent, ExtentObservation};

mod flow;

pub use flow::{EdgePath, ExecutionGraph};

mod state;

pub use state::{ActivationId, ActivationTarget, CallActivation, ClosureId, CellId, CellObservation, CellState, CellVersion, EvaluationIds, GeneratedSymbol, InputBoundary, Memory, MemoryChange, MemoryChangeKind, OperandObservationId, RefinementEvidence, ReturningState};

mod scheduler;
mod exact_cycle;
pub use exact_cycle::ExactCycleCertificate;
mod evaluate;
mod proof_root;
mod root_proof_inventory;

pub use evaluate::{RuntimeCorridorEvidence, RuntimeIndexRelation, AnalysisOperand, CallCompletion, ClosedReturn, ConditionalReturnSeed, ConditionedReturn, ContractFailure, DeferredCycle, ExecutionPartition, NarrowDiscard, OpaqueCallable, OpaqueCheckedReference, ObservationEffect, ObservationEffectKind, ObservedAllocatorSlot, ObservedCall, ObservedCallSite, PendingExecution, PlaceObservation, PlaceObservations, PreparedSourceSite, StaticSourceMetadata, RegionDemand, RegionInput, RegionInputOutcome, RegionInputs, RegionObservedOperand, RegionOperandObservation, RegionMatchObservation, ReturnFacts, ReturnRefinement, RootCall, ReboundArray, SymbolicClosure, SymbolicEnum, SymbolicPlace, SymbolicRecord, Value};

mod parameter;
pub use parameter::{CompileParameterInput, CompileParameterSelection, CompileParameterSite, CompileParameterValue, PreparedCompileParameter, SelectedCompileParameter, RuntimeResolvedParameterDefault};

mod scalar_order;
mod integer_float;
mod float_projection;
mod float_integer;
mod machine_scalar;
pub use scalar_order::FiniteOrder;
pub use integer_float::{IntegerFloat, RoundedIntegerFloat};
pub use float_projection::FloatProjection;
pub use float_integer::FloatIntegerProjection;

mod integer_quotient;
mod integer_product;
mod reciprocal_quotient;
pub use reciprocal_quotient::{DivisorMultiple, DivisorRemainder, ReciprocalQuotient};
pub use integer_product::{IntegerProduct, SquareProgression};
pub use integer_quotient::IntegerQuotient;
mod machine_residue;
pub use machine_residue::MachineResidue;

mod pure;

pub use pure::{PureOp, PurePartition};

mod scaled_integer;
pub use scaled_integer::ScaledInteger;
mod raw_affine;
pub use raw_affine::RawByteAddress;
mod raw;
pub use raw::RawAllocation;

mod array;
mod array_index;
pub use array_index::ArrayIndex;

pub use array::{ArrayProjection, InitializedArray, SparseArray};

mod cells;

pub use cells::{ArrayCells, CellContent, InitialCellOutcome, InitialCells, InitialRead};

mod precision;

pub use precision::{observe_scalar, ScalarPrecision, TypedObservation};

mod trace;

pub use trace::{PathTrace, TraceStep};

mod selected_state;
pub use selected_state::{ConcreteCompileLiteral, ConcreteCompileValue, GeneratedArrayBasis, IntegerInterval, IntegerProgression, SelectedGeneratedArray, SelectedSparseCell, SelectedSparseObservations, SelectedState, SelectedValue, SelectedVariableSparseArray, SelectedVariant};

mod artifact_inventory;
pub use artifact_inventory::{
    CompileParameterDefaultSite, CompiledParameterDefaultReceipt, RuntimeArtifactDeclaration, RuntimeArtifactDiscovery, RuntimeArtifactInputs, RuntimeArtifactObservation,
    RuntimeArtifactSelection, observe_runtime_base_artifacts, observe_runtime_base_artifacts_and_package_defaults,
};
mod check_roots;
pub(crate) use check_roots::TargetMainSelection;
pub(crate) use evaluate::TargetFinalPolicy;
pub use check_roots::{AdditionalBindingRoot, AdditionalRoot, CheckFailure, CheckRoots, CheckRun, CheckVerdict, ClosedContracts, RootContext, RootCoverage, TargetMainFlow};

mod authored_output;
pub use authored_output::{AuthoredCheckOutput, AuthoredFile, AuthoredFileContent, AuthoredOutputError};
