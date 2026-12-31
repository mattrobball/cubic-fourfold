module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.monomial_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_invariant_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.cone_bulk_zero_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.coefficients

/-!
The maps on the completed cone-bulk ring over a completed ring of Laurent scalars that are given by
their action on the coefficients: the scalars, the constant term, the sign of `z`, the parity.
-/

public section

open scoped DirectSum BigOperators TensorProduct
open CategoryTheory HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

open scoped Classical in
/-- The Laurent scalars map to the completed cone-bulk ring as constants. -/
theorem exists_coneBulk_scalarMap {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d) :
    let 𝓡 := degreewiseBulkCoordinateCompletion data.quotData
    let coeff := coneBulkCoefficient data
    ∃ σ : S →+* 𝓡, ∀ β ν x, coeff β ν (σ x) = if β = 0 ∧ ν = (0, ∅) then x else 0 := by
  intro 𝓡 coeff
  refine ⟨(degreewiseCompletionCanonicalMap data.quotData).toRingHom.comp
    ((Algebra.TensorProduct.includeLeftRingHom).comp Algebra.TensorProduct.includeLeftRingHom),
    fun β ν x => ?_⟩
  have h := coneBulkCoefficient_monomial data x 0 (0, ∅) β ν
  have h1 : degreewiseCompletionCanonicalMap data.quotData
      ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (0 : M) (1 : ℂ)) ⊗ₜ[ℂ] 1) = 1 :=
    (degreewiseCompletionCanonicalMap data.quotData).toRingHom.map_one
  rw [h1] at h
  simp only [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one,
    Prod.mk.injEq] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact if_congr Iff.rfl rfl rfl

/-- The coefficient at curve class zero and empty bulk monomial is a ring map to the scalars. -/
theorem exists_coneBulk_constantTermMap {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d) (hwt : ∀ β, β ≠ 0 → 0 < wt β) :
    let 𝓡 := degreewiseBulkCoordinateCompletion data.quotData
    let coeff := coneBulkCoefficient data
    ∃ π : 𝓡 →+* S, ∀ x, π x = coeff 0 (0, ∅) x := by
  intro 𝓡 coeff
  obtain ⟨E, -, hE, -⟩ := coneBulkZeroRestriction_exists_continuousAlgHom data hwt
  exact ⟨E.toRingHom, fun x =>
    (hE x).symm.trans (LinearMap.congr_fun (coneBulkCoefficient_zero_eq_zeroRestriction data) x).symm⟩

/-- The substitution of `-z` for `z` and the parity involution of the completed cone-bulk ring over
the completed Laurent scalars, as linear maps given by signs on the coefficients. -/
theorem exists_coneBulk_signMaps {du : ℤ} (hdu : du < 0)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} (hwt : ∀ β, 0 ≤ wt β)
    (d : {a : ℕ // 0 < a} → ℕ) (laur : LaurentGradedCompletionData ℂ 2 du)
    (hlaur : laur = laurentGradedCompletion ℂ 2 (by decide) du hdu) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    let R₀ := laur.carrier
    let coeff₀ := laur.presentation.coefficient
    ∀ data : ConeBulkCompletionData ℂ R₀ laur.grading M degM wt d,
      data = coneBulkGradedCompletion ℂ R₀ laur.grading laur.presentation.isInternal
        laur.presentation.one_mem laur.presentation.mul_mem M degM wt hwt d →
      let 𝓡 := degreewiseBulkCoordinateCompletion data.quotData
      let coeff := coneBulkCoefficient data
      ∃ zNeg parity : 𝓡 →ₗ[ℂ] 𝓡,
        (∀ β ν z k x, coeff₀ z k (coeff β ν (zNeg x)) = (-1 : ℂ) ^ z * coeff₀ z k (coeff β ν x)) ∧
        ∀ β ν z k x, coeff₀ z k (coeff β ν (parity x)) =
          (-1 : ℂ) ^ ν.2.card * coeff₀ z k (coeff β ν x) := by
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  intro R₀ coeff₀ data hdata 𝓡 coeff
  obtain ⟨τ, z, a, Q, b, hco, ⟨ops⟩⟩ := laurentConeBulkOperators_nonempty du hdu laur hlaur M degM wt
    hwt d data hdata (degreewiseBulkCoordinateCompletion data.quotData) rfl
  obtain ⟨rho, hrho, hz⟩ := exists_coneBulkCoefficient_reflection du hdu laur M degM wt d data
    (degreewiseBulkCoordinateCompletion data.quotData) τ z a Q b hco ops rfl
  have hp := coneBulkCoefficient_parity du hdu laur M degM wt d data
    (degreewiseBulkCoordinateCompletion data.quotData) τ z a Q b hco ops rfl
  refine ⟨ops.reflect.toLinearMap, ops.parity.toLinearMap, fun β ν j k x => ?_, fun β ν j k x => ?_⟩
  · have h := hz β ν x
    exact (congrArg (laur.presentation.coefficient j k) h).trans (hrho j k _)
  · have h := hp β ν x
    exact (congrArg (laur.presentation.coefficient j k) h).trans (map_smul _ _ _)

end HodgeAtoms
