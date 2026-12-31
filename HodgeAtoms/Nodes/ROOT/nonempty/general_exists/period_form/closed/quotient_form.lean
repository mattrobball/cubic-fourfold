module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed.one_form_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed.ext_deriv_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed.det_wedge
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.MvPolynomial.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

public section

open MvPolynomial ContinuousAlternatingMap
open scoped ContDiff

namespace HodgeAtoms

/-- The real derivative of the value of a complex polynomial. -/
theorem fderiv_real_eval {ι : Type*} [Fintype ι] (F : MvPolynomial ι ℂ) (x v : ι → ℂ) :
    fderiv ℝ (fun y : ι → ℂ => eval y F) x v = ∑ i, eval x (pderiv i F) * v i := by
  rw [((F.hasFDerivAt_eval x).restrictScalars ℝ).fderiv]
  simp

/-- The points where the gradient of a polynomial is not zero form an open set. -/
theorem eventually_exists_pderiv_ne {ι : Type*} [Fintype ι] {F : MvPolynomial ι ℂ} {x : ι → ℂ}
    (hx : ∃ i, eval x (pderiv i F) ≠ 0) :
    ∀ᶠ y in nhds x, ∃ i, eval y (pderiv i F) ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  filter_upwards [(contDiff_eval_real (m := 0) (pderiv i F)).continuous.continuousAt.eventually_ne hi]
    with y hy using ⟨i, hy⟩

/-- **The quotient form.** Let `F` be homogeneous of degree `d + 1`, `N` its dual vector field and
`D` the determinant form. There is a form `ρ`, smooth where the gradient of `F` is not zero, with
`dF ∧ ρ = d (ι_N D)`, with `ρ (t y) = t ^ (-(2 d + 1)) ρ y`, and whose contraction with `y` is the
period lift. -/
@[blueprint "nl_quotient_form"]
theorem exists_quotient_form {n d : ℕ} {F : MvPolynomial (Fin (n + 2)) ℂ}
    (hF : F.IsHomogeneous (d + 1)) :
    ∃ ρ : (Fin (n + 2) → ℂ) → (Fin (n + 2) → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ,
      (∀ y, periodLift F y = (ρ y).curryLeft y) ∧
      (∀ y, (∃ i, eval y (pderiv i F) ≠ 0) → ContDiffAt ℝ ∞ ρ y) ∧
      (∀ y, (∃ i, eval y (pderiv i F) ≠ 0) →
        alternatizeUncurryFin ((fderiv ℝ (fun z => eval z F) y).smulRight (ρ y)) =
          extDeriv (fun z => (complexDetForm (n + 2)).curryLeft (dualVector F z)) y) ∧
      (∀ t : ℝ, t ≠ 0 → ∀ y, ρ (t • y) = (t ^ (2 * d + 1))⁻¹ • ρ y) := by
  set η : (Fin (n + 2) → ℂ) → (Fin (n + 2) → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ :=
    fun z => (complexDetForm (n + 2)).curryLeft (dualVector F z) with hη
  have hNs (y : Fin (n + 2) → ℂ) (hy : ∃ i, eval y (pderiv i F) ≠ 0) :
      ContDiffAt ℝ ∞ (dualVector F) y := contDiffAt_dualVector F y hy
  have hηs (y : Fin (n + 2) → ℂ) (hy : ∃ i, eval y (pderiv i F) ≠ 0) : ContDiffAt ℝ ∞ η y :=
    (complexDetForm (n + 2)).curryLeft.contDiff.contDiffAt.comp y (hNs y hy)
  have hθs (y : Fin (n + 2) → ℂ) (hy : ∃ i, eval y (pderiv i F) ≠ 0) :
      ContDiffAt ℝ ∞ (extDeriv η) y := TauCeti.contDiffAt_extDeriv (hηs y hy) (by simp)
  have hl (y v : Fin (n + 2) → ℂ) := fderiv_real_eval F y v
  have hlN (y : Fin (n + 2) → ℂ) (hy : ∃ i, eval y (pderiv i F) ≠ 0) :
      fderiv ℝ (fun z => eval z F) y (dualVector F y) = 1 := by
    rw [hl, sum_pderiv_mul_dualVector F y hy]
  have hlN' (y : Fin (n + 2) → ℂ) (hy : ∃ i, eval y (pderiv i F) ≠ 0) :
      fderiv ℝ (fun z => eval z F) y (Complex.I • dualVector F y) = Complex.I := by
    have h := sum_pderiv_mul_dualVector F y hy
    rw [hl]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ Complex.I]
    rw [← Finset.mul_sum, h, mul_one]
  refine ⟨fun y => (1 / 2 : ℂ) • ((extDeriv η y).curryLeft (dualVector F y) -
    Complex.I • (extDeriv η y).curryLeft (Complex.I • dualVector F y)), ?_, ?_, ?_, ?_⟩
  · exact fun y => periodLift_eq F y
  · intro y hy
    exact ((contDiffAt_curryLeft (hθs y hy) (hNs y hy)).sub
      ((contDiffAt_curryLeft (hθs y hy) ((hNs y hy).const_smul Complex.I)).const_smul
        Complex.I)).const_smul (1 / 2 : ℂ)
  · intro y hy
    refine eq_oneFormWedge_of_wedge_eq_zero ?_ (hlN y hy) (hlN' y hy)
    have h := extDeriv_fderiv_wedge (contDiff_eval_real F).contDiffAt (hηs y hy)
    have hev : (fun z => alternatizeUncurryFin
        ((fderiv ℝ (fun w => eval w F) z).smulRight (η z))) =ᶠ[nhds y]
          fun _ => complexDetForm (n + 2) := by
      filter_upwards [eventually_exists_pderiv_ne hy] with z hz
      exact oneFormWedge_curryLeft_complexDetForm (hl z) (hlN z hz)
    rw [hev.extDeriv_eq] at h
    have h0 : extDeriv (fun _ : Fin (n + 2) → ℂ => complexDetForm (n + 2)) y = 0 := by
      ext v
      simp [extDeriv, alternatizeUncurryFin_apply]
    rw [h0] at h
    exact neg_eq_zero.mp h.symm
  · intro t ht y
    have hN (z : Fin (n + 2) → ℂ) : dualVector F (t • z) = (t ^ d)⁻¹ • dualVector F z := by
      have h := dualVector_smul hF (c := (t : ℂ)) (by exact_mod_cast ht) z
      have h1 (c : ℝ) (w : Fin (n + 2) → ℂ) : (c : ℂ) • w = c • w := by
        funext i
        simp
      rw [h1] at h
      rw [h, ← h1]
      simp
    have hθ : extDeriv η (t • y) = (t⁻¹ * (t ^ d)⁻¹) • extDeriv η y := by
      have h1 : (fun z => η (0 + t • z)) = (t ^ d)⁻¹ • η := by
        funext z
        rw [zero_add, Pi.smul_apply, hη]
        simp only [hN, map_smul]
      have h2 := TauCeti.extDeriv_comp_add_smul 0 t η y
      rw [h1, extDeriv_smul, zero_add] at h2
      rw [mul_smul, h2, smul_smul, inv_mul_cancel₀ ht, one_smul]
    have hc : (t ^ (2 * d + 1))⁻¹ = (t⁻¹ * (t ^ d)⁻¹) * (t ^ d)⁻¹ := by
      rw [pow_succ, two_mul, pow_add, mul_inv, mul_inv]
      ring
    simp only [hN, hθ, hc]
    ext v
    simp only [_root_.smul_apply, _root_.sub_apply, curryLeft_apply_apply,
      smul_comm Complex.I ((t ^ d)⁻¹ : ℝ) (dualVector F y)]
    have hv (β : (Fin (n + 2) → ℂ) [⋀^Fin (n + 2)]→L[ℝ] ℂ) (c : ℝ) (w : Fin (n + 2) → ℂ) :
        β (Matrix.vecCons (c • w) v) = c • β (Matrix.vecCons w v) := by
      rw [← curryLeft_apply_apply, ← curryLeft_apply_apply, map_smul, _root_.smul_apply]
    simp only [hv, Complex.real_smul, smul_eq_mul]
    push_cast
    ring

end HodgeAtoms
