module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv

public section

namespace HodgeAtoms

/-- **Contraction with the Euler field.** Let `ρ` be a differential form of degree `k + 1` whose
derivative at `x` in the direction `x` is `-(k + 1) ρ x`. Then the exterior derivative at `x` of the
contraction of `ρ` with the field `y ↦ y` is minus the contraction of `dρ` with `x`. -/
@[blueprint "nl_extDeriv_euler_contraction"]
theorem extDeriv_curryLeft_self {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} {ρ : E → E [⋀^Fin (k + 1)]→L[ℝ] G} {x : E}
    (hρ : DifferentiableAt ℝ ρ x) (hx : fderiv ℝ ρ x x = (-((k : ℝ) + 1)) • ρ x) :
    extDeriv (fun y => (ρ y).curryLeft y) x = -(extDeriv ρ x).curryLeft x := by
  have h := TauCeti.lieDerivForm_eq_curryLeft_extDeriv_add (V := fun y : E => y) hρ
    differentiableAt_id
  have h0 : TauCeti.lieDerivForm (fun y : E => y) ρ x = 0 := by
    ext v
    rw [TauCeti.lieDerivForm_apply, hx]
    simp only [fderiv_fun_id, ContinuousLinearMap.id_apply, Function.update_eq_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, _root_.smul_apply]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]
    simp
  rw [h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

end HodgeAtoms
