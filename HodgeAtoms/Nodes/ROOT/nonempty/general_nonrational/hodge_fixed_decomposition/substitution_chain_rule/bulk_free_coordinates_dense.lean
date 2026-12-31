module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Complex

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense.continuous_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_t2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_canonical_adjoin_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_actual_dense_of_canonical

public section

namespace HodgeAtoms

/-- The parity-fixed common kernel of the bulk derivatives together with the bulk coordinates
generates a dense subalgebra of the actual completed algebra. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense"]
theorem bulkFreeCoordinatesDense
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b) :
    ContinuousAdd T ∧ ContinuousConstSMul ℂ T ∧ T2Space T ∧ Dense
      (Algebra.adjoin ℂ
        ({y : T | (∀ k, ops.bulkDerivative k y = 0) ∧ ops.parity y = y} ∪ Set.range b) : Set T) := by
  obtain ⟨degA, -, laur, -, degC, wt, -, data, -, s, -, -, hcoords, hscalar, -, hparity, -,
    hbulk, -⟩ := ops.actual
  have hA : (degreewiseBulkCoordinateCompletion data.quotData : AlgCat ℂ) =
      AlgCat.of ℂ T := hcoords.1
  have hτ : HEq ‹TopologicalSpace T›
      (degreewiseCompletionTopology data.quotData) := hcoords.2.1
  obtain ⟨hadd, hsmul⟩ := degreewiseCompletionContinuousOperations data.quotData hA hτ
  have hT2 : T2Space T := bulkFreeSubstitutionActualT2 data.quotData hA hτ
  have hdense := bulkFreeSubstitutionActualDenseOfCanonical degA laur degC wt data s hcoords
    hscalar (bulkFreeSubstitutionCanonicalAdjoinDense degA laur degC wt data)
  refine ⟨hadd, hsmul, hT2, hdense.mono (SetLike.coe_subset_coe.mpr (Algebra.adjoin_mono ?_))⟩
  rintro x (⟨f, rfl⟩ | rfl | ⟨q, rfl⟩ | ⟨k, rfl⟩)
  · exact Or.inl ⟨fun k => hbulk k f, hparity f⟩
  · exact Or.inl ⟨ops.bulkDerivative_z, ops.parity_z⟩
  · exact Or.inl ⟨fun k => ops.bulkDerivative_Q k q, ops.parity_Q q⟩
  · exact Or.inr ⟨k, rfl⟩

end HodgeAtoms
