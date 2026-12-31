module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.complex_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.formula
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The complex linear part of a real linear map is complex linear. -/
theorem complexPart_smul {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (L : V →L[ℝ] W) (b : ℂ) (u : V) :
    L (b • u) - Complex.I • L (Complex.I • b • u) =
      b • (L u - Complex.I • L (Complex.I • u)) := by
  have h1 : b • u = b.re • u + b.im • (Complex.I • u) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  have h2 : Complex.I • b • u = b.re • (Complex.I • u) - b.im • u := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1
    conv_lhs => rw [← Complex.re_add_im b]
    linear_combination (b.im : ℂ) * Complex.I_sq
  rw [h2, h1, map_add, map_sub, map_smul L b.re u, map_smul L b.im (Complex.I • u),
    map_smul L b.re (Complex.I • u), map_smul L b.im u]
  generalize L u = p
  generalize L (Complex.I • u) = q
  simp only [← Complex.coe_smul]
  have hb : b = (b.re : ℂ) + (b.im : ℂ) * Complex.I := (Complex.re_add_im b).symm
  generalize (b.re : ℂ) = s at hb ⊢
  generalize (b.im : ℂ) = t at hb ⊢
  rw [hb]
  match_scalars
  · ring
  · linear_combination t * Complex.I_sq

variable {k d : ℕ} {F : MvPolynomial (Fin (k + 1 + 2)) ℂ}

/-- The gradient of a homogeneous polynomial is not zero at `c x` if it is not zero at `x`. -/
theorem exists_pderiv_ne_smul (hF : F.IsHomogeneous (d + 1)) {c : ℂ} (hc : c ≠ 0)
    {x : Fin (k + 1 + 2) → ℂ} (hx : ∃ i, eval x (pderiv i F) ≠ 0) :
    ∃ i, eval (c • x) (pderiv i F) ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  have : eval (c • x) (pderiv i F) = c ^ d * eval x (pderiv i F) := by
    simpa using (hF.pderiv (i := i)).eval_smul c x
  rw [this]
  exact mul_ne_zero (pow_ne_zero d hc) hi

/-- **The period lift has weight zero.** Let `F` be homogeneous of degree `d + 1` in `2 d + 2`
variables. The period lift does not change when the point and the vectors are multiplied by the same
complex number. -/
@[blueprint "nl_period_lift_invariant"]
theorem periodLift_smul (hk : k + 1 = 2 * d) (hF : F.IsHomogeneous (d + 1)) {c : ℂ} (hc : c ≠ 0)
    (x : Fin (k + 1 + 2) → ℂ) (hx : ∃ i, eval x (pderiv i F) ≠ 0)
    (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
    periodLift F (c • x) (fun j => c • v j) = periodLift F x v := by
  have hcd : c ^ d ≠ 0 := pow_ne_zero d hc
  have hL (u : Fin (k + 1 + 2) → ℂ) : fderiv ℝ (dualVector F) (c • x) u =
      (c ^ d)⁻¹ • fderiv ℝ (dualVector F) x (c⁻¹ • u) := by
    rw [← fderiv_dualVector_smul hF hc, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hN : dualVector F (c • x) = (c ^ d)⁻¹ • dualVector F x := dualVector_smul hF hc x
  have hP : (1 / 2 : ℂ) • (fderiv ℝ (dualVector F) (c • x) (dualVector F (c • x)) -
      Complex.I • fderiv ℝ (dualVector F) (c • x) (Complex.I • dualVector F (c • x))) =
      ((c ^ d)⁻¹ * (c⁻¹ * (c ^ d)⁻¹)) • ((1 / 2 : ℂ) •
        (fderiv ℝ (dualVector F) x (dualVector F x) -
          Complex.I • fderiv ℝ (dualVector F) x (Complex.I • dualVector F x))) := by
    have h := complexPart_smul (fderiv ℝ (dualVector F) x) (c⁻¹ * (c ^ d)⁻¹) (dualVector F x)
    rw [hL, hL, hN, smul_smul c⁻¹, smul_comm c⁻¹ Complex.I, smul_smul c⁻¹,
      smul_comm Complex.I (c ^ d)⁻¹, ← smul_sub, h]
    simp only [smul_smul]
    congr 1
    ring
  have hc1 : c ^ (k + 1) = c ^ d * c ^ d := by rw [hk, two_mul, pow_add]
  rw [periodLift_apply hF _ (exists_pderiv_ne_smul hF hc hx), periodLift_apply hF x hx]
  congr 1
  · have h := complexDetForm_smul_rows
      (vecCons ((c ^ d)⁻¹ * (c⁻¹ * (c ^ d)⁻¹)) (fun _ : Fin (k + 1 + 1) => c))
      (vecCons ((1 / 2 : ℂ) • (fderiv ℝ (dualVector F) x (dualVector F x) -
          Complex.I • fderiv ℝ (dualVector F) x (Complex.I • dualVector F x))) (vecCons x v))
    have hp : (∏ i, vecCons ((c ^ d)⁻¹ * (c⁻¹ * (c ^ d)⁻¹))
        (fun _ : Fin (k + 1 + 1) => c) i) = 1 := by
      rw [Fin.prod_univ_succ]
      simp only [cons_val_zero, cons_val_succ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [pow_succ, hc1]
      field_simp
    rw [hp, one_mul] at h
    rw [← h, hP]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h := complexDetForm_smul_rows
      (vecCons ((c ^ d)⁻¹) (vecCons ((c ^ d)⁻¹) (fun _ : Fin (k + 1) => c)))
      (vecCons (fderiv ℝ (dualVector F) x (v j))
        (vecCons (dualVector F x) (vecCons x (j.removeNth v))))
    have hp : (∏ i, vecCons ((c ^ d)⁻¹) (vecCons ((c ^ d)⁻¹) (fun _ : Fin (k + 1) => c)) i) = 1 := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [cons_val_zero, cons_val_succ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [hc1]
      field_simp
    rw [hp, one_mul] at h
    rw [← h, fderiv_dualVector_smul hF hc, hN]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i) i <;>
      simp [Fin.removeNth]

/-- **The period lift is zero on the line of the point.** If one of the vectors is a complex multiple
of `x`, then the value of the period lift at `x` is zero. -/
theorem periodLift_eq_zero_of_smul_self (hF : F.IsHomogeneous (d + 1)) (x : Fin (k + 1 + 2) → ℂ)
    (hx : ∃ i, eval x (pderiv i F) ≠ 0) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) (i : Fin (k + 1))
    (c : ℂ) (hv : v i = c • x) : periodLift F x v = 0 := by
  rw [periodLift_apply hF x hx, complexDetForm_eq_zero_of_smul (i := i.succ.succ)
    (j := (0 : Fin (k + 1 + 1)).succ) (c := c)
    (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)) (by simpa using hv),
    zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne i j with rfl | hij
  · rw [complexDetForm_eq_zero_of_smul (i := 0) (j := (0 : Fin (k + 1 + 1)).succ)
      (c := -((d : ℂ) * c)) (Fin.succ_ne_zero _).symm
      (by simp [hv, fderiv_dualVector_complex_smul_self hF x hx]), mul_zero]
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
    rw [complexDetForm_eq_zero_of_smul (i := l.succ.succ.succ)
      (j := (0 : Fin (k + 1)).succ.succ) (c := c)
      (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h)))
      (by simp [Fin.removeNth, hl, hv]), mul_zero]

end HodgeAtoms
