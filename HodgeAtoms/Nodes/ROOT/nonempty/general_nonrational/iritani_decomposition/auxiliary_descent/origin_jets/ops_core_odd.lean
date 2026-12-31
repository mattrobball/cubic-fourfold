module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.origin_jets.completed_odd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.substitution_chain_rule.bulk_free_coordinates_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.cone_bulk_zero_restriction_continuous_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction.api

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The surviving bulk coefficient statement for the completed algebra itself, odd case: for
cone-bulk completion data over the graded Laurent scalars, with the completion topology and
canonical coordinates, the coefficient at curve class `0` and the single odd bulk monomial
`b_k` (`d k` odd) equals the zero restriction of the `k`-th bulk derivative. -/
theorem surviving_bulk_coefficient_core_odd
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (hwt_pos : ∀ q : C, q ≠ 0 → 0 < wt q)
    {d : {k : ℕ // 0 < k} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
    (k : {k : ℕ // 0 < k}) (hk : Odd (d k)) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
      degreewiseCompletionTopology data.quotData
    ∀ (ops : @LaurentConeBulkOperators (degreewiseBulkCoordinateCompletion data.quotData)
        _ _ (degreewiseCompletionTopology data.quotData) C _ d
        (laurentConeBulkGenerators degA laur C degC wt d data).1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.1
        (laurentConeBulkGenerators degA laur C degC wt d data).2.2.2)
      (y : degreewiseBulkCoordinateCompletion data.quotData),
      coneBulkCoefficient data 0 (0, {⟨k, hk⟩}) y =
        coneBulkZeroRestriction data (ops.bulkDerivative k y) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  letI : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  intro ops y
  obtain ⟨E, hEcont, hEeq, hEkill⟩ :=
    coneBulkConstantTerm_levelZeroLift_exists_continuousAlgHom data hwt_pos
  have hEr : ∀ x, E x = coneBulkZeroRestriction data x := by
    intro x
    rw [hEeq x, coneBulkZeroRestriction_def]
  letI : TopologicalSpace laur.1 := ⊥
  haveI : DiscreteTopology laur.1 := ⟨rfl⟩
  have hparityE : ∀ f, E (ops.parity f) = E f := by
    intro f
    obtain ⟨-, -, -, hdense⟩ := bulkFreeCoordinatesDense ops
    refine zeroRestrictionGeneratorCriterion E ops.parity hEcont ops.parity_continuous
      hdense (fun s hs => hs.2) (fun l => hEkill l) (fun l => ?_) f
    rw [ops.parity_b l]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hzero_mul : ∀ f g : degreewiseBulkCoordinateCompletion data.quotData,
      coneBulkZeroRestriction data (f * g) =
        coneBulkZeroRestriction data f * coneBulkZeroRestriction data g := by
    intro f g
    rw [← hEr (f * g), ← hEr f, ← hEr g, map_mul]
  have hpar : ∀ f : degreewiseBulkCoordinateCompletion data.quotData,
      coneBulkZeroRestriction data (ops.parity f) =
        coneBulkZeroRestriction data f := by
    intro f
    rw [← hEr (ops.parity f), ← hEr f, hparityE f]
  have hderivLeib : ∀ f g, coneBulkZeroRestriction data (ops.bulkDerivative k (f * g)) =
      coneBulkZeroRestriction data (ops.bulkDerivative k f) * coneBulkZeroRestriction data g +
      coneBulkZeroRestriction data f * coneBulkZeroRestriction data (ops.bulkDerivative k g) := by
    intro f g
    rw [ops.bulkDerivative_mul k f g, if_pos hk, map_add, hzero_mul, hzero_mul, hpar]
  exact coneBulkSingletonCoefficient_eq_zeroRestriction_derivative_odd degA hdegA laur
    degC wt hwt_pos data k hk (ops.bulkDerivative k) (ops.bulkDerivative_continuous k)
    hderivLeib (ops.bulkDerivative_z k) (ops.bulkDerivative_a k)
    (fun c => ops.bulkDerivative_Q k c) (fun l => ops.bulkDerivative_b k l) y

end HodgeAtoms
