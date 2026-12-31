module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed.one_form_wedge
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

open ContinuousAlternatingMap

namespace HodgeAtoms

/-- The product of a complex linear one-form with the determinant form is zero. -/
theorem oneFormWedge_complexDetForm {n : ℕ} {l : (Fin n → ℂ) →L[ℝ] ℂ} {c : Fin n → ℂ}
    (hl : ∀ v, l v = ∑ i, c i * v i) :
    alternatizeUncurryFin (l.smulRight (complexDetForm n)) = 0 := by
  ext v
  rw [oneFormWedge_apply]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i => Matrix.vecCons (l (v i)) (v i)
  have hM : M.det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Matrix.vecCons (-1) c, ?_, ?_⟩
    · intro h
      simpa using congrFun h 0
    · funext i
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hl, mul_comm]
  rw [Matrix.det_succ_column_zero] at hM
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hM
  rw [complexDetForm_apply, mul_assoc]
  rfl

/-- **Contraction and product.** For a complex linear one-form `l` and a vector `N` with `l N = 1`,
the product of `l` with the contraction of the determinant form with `N` is the determinant form. -/
@[blueprint "nl_one_form_wedge_det"]
theorem oneFormWedge_curryLeft_complexDetForm {n : ℕ} {l : (Fin (n + 1) → ℂ) →L[ℝ] ℂ}
    {c : Fin (n + 1) → ℂ} (hl : ∀ v, l v = ∑ i, c i * v i) {N : Fin (n + 1) → ℂ} (hN : l N = 1) :
    alternatizeUncurryFin (l.smulRight ((complexDetForm (n + 1)).curryLeft N)) =
      complexDetForm (n + 1) := by
  ext v
  have h := oneFormWedge_vecCons l (complexDetForm (n + 1)) N v
  rw [oneFormWedge_complexDetForm hl, hN] at h
  simp only [_root_.zero_apply] at h
  linear_combination h

end HodgeAtoms
