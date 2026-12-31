module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.cone_restriction_zero

public section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The restriction to `Q = b = 0` of an element of the target completion vanishes if, for a
completion package `D` equal to the target one, every degree component of the element agrees at
level `0` with that of a cone tensor without constant term. -/
theorem coneBulkZeroRestriction_eqToIso_eq_zero_of_data
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {N : Type} [AddCommMonoid N] {d : {a : ℕ // 0 < a} → ℕ}
    (tc : Σ (QW : AddSubmonoid N) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
      ConeBulkCompletionData R S GS QW degQ eQ d)
    {M : AddSubmonoid N} {degM : M →+ ℤ} {wt : M →+ ℝ}
    (D : ConeBulkCompletionData R S GS M degM wt d)
    (htc : tc = ⟨M, degM, wt, D⟩)
    {T : AlgCat R} (heq : T = coneBulkCompletedAlgebra tc.2.2.2) (hT : D.algebra = T) (y : T)
    (h : ∀ w : ℤ, ∃ z, coneBulkConstantTerm R S M d z = 0 ∧
      (D.quotData.quotientTower w).limπ 0
          (degreewiseCompletionComponent D.quotData
            ((eqToIso (hT.symm.trans D.algebra_eq)).toAlgEquiv y) w) =
        (D.quotData.quotientTower w).limπ 0 (degreewiseCompletionComponent D.quotData
          (degreewiseCompletionCanonicalMap D.quotData z) w)) :
    coneBulkZeroRestriction tc.2.2.2 ((eqToIso heq).toAlgEquiv y) = 0 := by
  subst htc
  subst hT
  refine coneBulkZeroRestriction_eq_zero_of_level_zero_rep D _ fun w => ?_
  exact h w

/-- The constant term of a finite combination of cone tensors vanishes if it does so on every term
with a nonzero scalar. -/
theorem coneBulkConstantTerm_sum_smul_eq_zero
    {R : Type} [CommRing R] {S : Type} [AddCommGroup S] [Module R S]
    {M : Type} [AddCommMonoid M] {d : {a : ℕ // 0 < a} → ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → R)
    (z : ι → (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)))
    (h : ∀ m ∈ s, c m ≠ 0 → coneBulkConstantTerm R S M d (z m) = 0) :
    coneBulkConstantTerm R S M d (∑ m ∈ s, c m • z m) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [map_smul]
  by_cases h0 : c m = 0
  · rw [h0, zero_smul]
  · rw [h m hm h0, smul_zero]

/-- A signed cone tensor at a nonzero curve index has no constant term. -/
theorem coneBulkConstantTerm_units_smul_single_tmul
    {R : Type} [CommRing R] {S : Type} [AddCommGroup S] [Module R S]
    {M : Type} [AddCommMonoid M] {d : {a : ℕ // 0 < a} → ℕ} (u : ℤˣ) (s : S) (p : M) (hp : p ≠ 0)
    (b : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
      ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) :
    coneBulkConstantTerm R S M d (u • ((s ⊗ₜ[R] AddMonoidAlgebra.single p (1 : R)) ⊗ₜ[R] b)) =
      0 := by
  rw [Units.smul_def, map_zsmul]
  refine smul_eq_zero_of_right _ ?_
  have h0 : (AddMonoidAlgebra.single p (1 : R)).coeff 0 = 0 := by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hp.symm]
  unfold coneBulkConstantTerm
  rw [coneTensorCoefficient_tmul]
  exact smul_eq_zero_of_right _ (by rw [h0, zero_smul])

end HodgeAtoms
