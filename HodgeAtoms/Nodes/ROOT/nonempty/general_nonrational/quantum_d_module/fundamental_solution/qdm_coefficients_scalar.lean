module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.z_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_ring
import Mathlib.Data.Finsupp.Order

public section

open scoped Classical DirectSum

namespace HodgeAtoms

/-- Left multiplication by a constant of degree zero acts coefficientwise. -/
theorem zBulkSeriesCoefficient_mul_degree_zero
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (r : R) (hr : r ∈ pieces 0) (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
    (x : (zBulkSeriesRing pieces d ε hEven hParity).1.1) :
    zBulkSeriesCoefficient pieces d ε hEven hParity w I hI
        ((zBulkSeriesRing pieces d ε hEven hParity).1.2.1.1 r * x) =
      r * zBulkSeriesCoefficient pieces d ε hEven hParity w I hI x := by
  let δ : WithBot J → ℤ := fun j => Option.elim j 2 d
  let p : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hp : ∀ j, (δ j : ZMod 2) = p j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let Index := {K : WithBot J →₀ ℕ // ∀ j, p j = 1 → K j ≤ 1}
  let fam : ℤ → Type _ := fun u => ∀ K : Index, pieces (u - Finsupp.weight δ K.1)
  let data := gradedCompletionIdentification_coefficientRing pieces δ p hEven hp
  let _ : DirectSum.GRing fam := data.choose
  let S := zBulkSeriesRing pieces d ε hEven hParity
  let c : S.1.1 := S.1.2.1.1 r
  have hc : c ∈ S.1.2.2 0 :=
    ⟨_, data.choose_spec.2.1.choose_spec.1 0 ⟨r, hr⟩ |>.symm⟩
  have hom : ∀ (v : ℤ) (y : S.1.1), y ∈ S.1.2.2 v →
      zBulkSeriesCoefficient pieces d ε hEven hParity w I hI (c * y) =
        r * zBulkSeriesCoefficient pieces d ε hEven hParity w I hI y := by
    intro v y hy
    rw [zBulkSeriesCoefficient_mul_mem_homogeneous pieces d ε hEven hParity
      0 v w c y hc hy, zero_add]
    by_cases hw : w = v
    · subst v
      rw [ite_eq_left rfl]
      have h0 : (0 : WithBot J →₀ ℕ) ∈ Finset.Iic I := Finset.mem_Iic.mpr zero_le
      rw [Finset.sum_eq_single_of_mem ⟨0, h0⟩ (Finset.mem_attach _ _)]
      · simp only [c, S, zBulkSeriesCoefficient_central_of_mem pieces d ε hEven hParity 0 r hr,
          ite_true, Finsupp.coe_zero, Pi.zero_apply, mul_zero, zero_mul, ite_self,
          Finset.sum_const_zero, pow_zero, one_smul, tsub_zero]
      · intro K _ hk
        have hk' : K.1 ≠ 0 := fun h => hk (Subtype.ext h)
        rw [zBulkSeriesCoefficient_central_of_mem pieces d ε hEven hParity 0 r hr,
          ite_eq_left rfl, ite_eq_right hk', zero_mul, smul_zero]
    · rw [ite_eq_right hw, zBulkSeriesCoefficient_eq_zero_of_mem pieces d ε hEven hParity
        (Ne.symm hw) I hI hy, mul_zero]
  change DirectSum ℤ fam at x
  induction x using DirectSum.induction_on with
  | zero => exact hom 0 0 (S.1.2.2 0).zero_mem
  | of v a => exact hom v _ ⟨a, rfl⟩
  | add x y hx hy =>
    let a : S.1.1 := x
    let b : S.1.1 := y
    change zBulkSeriesCoefficient pieces d ε hEven hParity w I hI (c * (a + b)) =
      r * zBulkSeriesCoefficient pieces d ε hEven hParity w I hI (a + b)
    rw [mul_add, zBulkSeriesCoefficient_add, hx, hy, zBulkSeriesCoefficient_add, mul_add]

end HodgeAtoms
