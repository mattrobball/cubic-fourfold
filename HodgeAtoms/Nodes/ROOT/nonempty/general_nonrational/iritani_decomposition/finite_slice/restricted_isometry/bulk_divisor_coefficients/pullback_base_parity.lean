module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- On a presented Laurent cone-and-bulk completion carrying an actual cone-bulk structure, the
parity involution of any Laurent cone-bulk operator family acts by the sign of the parity grading
on every homogeneous element. -/
theorem LaurentConeBulkOperators.parity_eq_sign_of_mem
    (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    {d : {a : ℕ // 0 < a} → ℕ} :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d)
      (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (he : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1
        laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A)
      (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (hstruct : IsActualConeBulkStructure data (eqToIso he).toAlgEquiv
        grading 𝒜 F),
      ∀ (q : ZMod 2) (x : A), x ∈ 𝒜 q →
        ops.parity x = (-1 : ℤ) ^ q.val • x := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro data A τ z a Q b hcoords ops he grading 𝒜 F hstruct q x hx
  have hcast : ((-1 : ℤ) ^ q.val) • x = ((-1 : ℂ) ^ q.val) • x := by
    rw [zsmul_eq_mul, Algebra.smul_def]
    congr 1
    norm_num [map_pow, map_neg, map_one]
  have hsign : ∀ n : ℕ, (((n : ZMod 2) = q) →
      ((-1 : ℂ) ^ n) = ((-1 : ℂ) ^ q.val)) := by
    intro n hn
    have hv : n % 2 = q.val := by
      have h := congrArg ZMod.val hn
      simpa [ZMod.val_natCast] using h
    have hq01 : q.val = 0 ∨ q.val = 1 := by
      have := ZMod.val_lt q
      omega
    rcases hq01 with h0 | h1
    · have hne : n % 2 = 0 := hv.trans h0
      rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      have hEven : Even n := by rw [Nat.even_iff, hne]
      simp [h0, hEven]
    · have hne : n % 2 = 1 := hv.trans h1
      rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
      have hOdd : ¬ Even n := by
        rw [Nat.even_iff, hne]
        decide
      simp [h1, hOdd]
  have hEq : (eqToIso he).toAlgEquiv (ops.parity x) =
      ((-1 : ℂ) ^ q.val) • (eqToIso he).toAlgEquiv x := by
    refine coneBulk_eq_of_laurentCoefficient laur data _ _ fun c mb n k => ?_
    simp only [map_smul]
    by_cases hcard : ((mb.2.card : ℕ) : ZMod 2) = q
    · rw [coneBulkCoefficient_parity degA hdegA laur C degC wt d data A τ z a Q b
        hcoords ops he c mb x, map_smul, hsign mb.2.card hcard]
    · rw [coneBulkCoefficient_parity degA hdegA laur C degC wt d data A τ z a Q b
        hcoords ops he c mb x,
        coneBulkCoefficient_eq_zero_of_mem_parity data (eqToIso he).toAlgEquiv
          grading 𝒜 F hstruct hx c mb hcard,
        smul_zero, map_zero]
      simp
  rw [hcast]
  apply (eqToIso he).toAlgEquiv.injective
  rw [hEq, map_smul]

end HodgeAtoms
