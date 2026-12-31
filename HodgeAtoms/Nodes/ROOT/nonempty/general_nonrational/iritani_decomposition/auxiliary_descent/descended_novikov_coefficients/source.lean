module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_exponent.zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.z_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
public import TauCeti.RingTheory.NovikovSeries.Grading
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

namespace HodgeAtoms

open scoped Classical

/-- The curve coefficients of a homogeneous component of a series: a component of degree `w`
keeps the coefficients at the curve classes of degree `w` and kills the others. -/
theorem novikovComponent_coeff
    {M : Type*} [AddCommMonoid M] {energy : M →+ ℝ}
    (R : Subalgebra ℂ (TauCeti.NovikovSeries ℂ M energy))
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces] (g : M → ℤ)
    (hg : ∀ (w : ℤ) (x : R), x ∈ pieces w → ∀ c : M, g c ≠ w → x.1.coeff c = 0)
    (f : R) (w : ℤ) (c : M) :
    (DirectSum.decompose pieces f w : R).1.coeff c = if g c = w then f.1.coeff c else 0 := by
  classical
  induction f using DirectSum.Decomposition.inductionOn pieces with
  | zero => simp
  | @homogeneous i m =>
    by_cases hw : w = i
    · subst w
      rw [DirectSum.decompose_of_mem_same pieces m.2]
      by_cases hc : g c = i
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc, hg i m.1 m.2 c hc]
    · rw [DirectSum.decompose_of_mem_ne pieces m.2 (Ne.symm hw)]
      by_cases hc : g c = w
      · rw [ite_eq_left hc, hg i m.1 m.2 c (fun h => hw (hc.symm.trans h))]
        simp
      · rw [ite_eq_right hc]
        simp
  | add a b ha hb =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      Subalgebra.coe_add, TauCeti.NovikovSeries.coeff_add, ha, hb, Subalgebra.coe_add,
      TauCeti.NovikovSeries.coeff_add]
    split_ifs <;> simp

/-- The signed bulk coefficient read of a curve series with no `z` and no bulk variable: it
is the curve coefficient at the constant monomial and vanishes at every other monomial. -/
theorem zBulkSeries_central_coeff
    {M : Type*} [AddCommMonoid M] {energy : M →+ ℝ}
    (R : Subalgebra ℂ (TauCeti.NovikovSeries ℂ M energy))
    (pieces : ℤ → Submodule ℂ R) [GradedAlgebra pieces] (g : M → ℤ)
    (hg : ∀ (w : ℤ) (x : R), x ∈ pieces w → ∀ c : M, g c ≠ w → x.1.coeff c = 0)
    {L : ℕ} (e : Fin L → ℕ)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2))
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
    (w : ℤ) (hw : m.1.1 = 0 → m.2 = (0, ∅) → w = g m.1.2)
    (ex : WithBot (Fin L) →₀ ℕ) (hex : ex = zBulkSignedExponent e m)
    (f : R) :
    (if h : ∀ i : WithBot (Fin L), Option.elim i 0 (fun k => (e k : ZMod 2)) = 1 → ex i ≤ 1 then
      (zBulkSeriesCoefficient (R := R) pieces (fun i => 2 - (e i : ℤ))
        (fun i => (e i : ZMod 2)) hEven hParity w ex h
        ((zBulkSeriesRing (𝕜 := ℂ) (R := R) pieces (fun i => 2 - (e i : ℤ))
          (fun i => (e i : ZMod 2)) hEven hParity).1.2.1.1 f)).1.coeff m.1.2
    else 0) = if m.1.1 = 0 ∧ m.2 = (0, ∅) then f.1.coeff m.1.2 else 0 := by
  subst hex
  rw [dite_eq_left (zBulkSignedExponent_admissible e m),
    zBulkSeriesCoefficient_central]
  have hz : zBulkSignedExponent e m = 0 ↔ m.1.1 = 0 ∧ m.2 = (0, ∅) := by
    rw [zBulkSignedExponent_eq_zero_iff]
    simp only [Prod.ext_iff]
  by_cases h : m.1.1 = 0 ∧ m.2 = (0, ∅)
  · rw [ite_eq_left (hz.mpr h), ite_eq_left h,
      novikovComponent_coeff R pieces g hg, ite_eq_left (hw h.1 h.2).symm]
  · rw [ite_eq_right (fun h0 => h (hz.mp h0)), ite_eq_right h]
    simp

end HodgeAtoms
