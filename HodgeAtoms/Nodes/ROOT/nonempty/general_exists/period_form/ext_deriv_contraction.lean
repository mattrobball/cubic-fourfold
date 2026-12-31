module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

public section

namespace HodgeAtoms

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Removing a later entry of a tuple keeps its first entry. -/
theorem removeNth_succ_vecCons {α : Type*} {m : ℕ} (i : Fin (m + 1)) (a : α)
    (t : Fin (m + 1) → α) :
    i.succ.removeNth (Matrix.vecCons a t) = Matrix.vecCons a (i.removeNth t) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp [Fin.removeNth]

/-- The exterior derivative of the contraction of a constant form with a vector field. -/
theorem extDeriv_curryLeft_apply {m : ℕ} (D : E [⋀^Fin (m + 1)]→L[ℝ] G) {N : E → E} {x : E}
    (hN : DifferentiableAt ℝ N x) (v : Fin (m + 1) → E) :
    extDeriv (fun y => D.curryLeft (N y)) x v =
      ∑ i : Fin (m + 1),
        (-1 : ℤ) ^ (i : ℕ) • D (Matrix.vecCons (fderiv ℝ N x (v i)) (i.removeNth v)) := by
  have h : HasFDerivAt (fun y => D.curryLeft (N y)) (D.curryLeft ∘L fderiv ℝ N x) x :=
    D.curryLeft.hasFDerivAt.comp x hN.hasFDerivAt
  rw [extDeriv_apply h.differentiableAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : HasFDerivAt (fun y => D.curryLeft (N y) (i.removeNth v))
      ((ContinuousAlternatingMap.apply ℝ E G (i.removeNth v)) ∘L
        (D.curryLeft ∘L fderiv ℝ N x)) x :=
    (ContinuousAlternatingMap.apply ℝ E G (i.removeNth v)).hasFDerivAt.comp x h
  rw [h2.fderiv]
  simp

/-- The exterior derivative of the contraction of a constant form with a vector field `N`, on
vectors `w, z, v₀, …, vₖ`. -/
@[blueprint "nl_extDeriv_contraction"]
theorem extDeriv_curryLeft_apply_vecCons {k : ℕ} (D : E [⋀^Fin (k + 1 + 2)]→L[ℝ] G) {N : E → E}
    {x : E} (hN : DifferentiableAt ℝ N x) (w z : E) (v : Fin (k + 1) → E) :
    extDeriv (fun y => D.curryLeft (N y)) x (Matrix.vecCons w (Matrix.vecCons z v)) =
      D (Matrix.vecCons (fderiv ℝ N x w) (Matrix.vecCons z v)) -
        D (Matrix.vecCons (fderiv ℝ N x z) (Matrix.vecCons w v)) +
        ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ) • D (Matrix.vecCons (fderiv ℝ N x (v j))
          (Matrix.vecCons w (Matrix.vecCons z (j.removeNth v)))) := by
  rw [extDeriv_curryLeft_apply D hN, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  congr 1
  · have h1 : (0 : Fin (k + 1 + 1)).succ.removeNth (Matrix.vecCons w (Matrix.vecCons z v)) =
        Matrix.vecCons w v := by
      rw [removeNth_succ_vecCons]
      rfl
    have h0 : (0 : Fin (k + 1 + 2)).removeNth (Matrix.vecCons w (Matrix.vecCons z v)) =
        Matrix.vecCons z v := rfl
    rw [h1]
    erw [h0]
    simp [sub_eq_add_neg]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [removeNth_succ_vecCons, removeNth_succ_vecCons]
    simp [pow_succ]

end HodgeAtoms
