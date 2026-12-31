module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

public section

namespace HodgeAtoms

/-- **Exterior derivative of a family of forms.** Let `ρ (a, x)` be a family of `m`-forms on `V`
depending on a parameter `a`, seen as a form on the product of the parameter space and `V`. Its
exterior derivative on one vector `(D, w)` and `m` vectors tangent to `V` is the derivative of `ρ` in
the parameter direction `D` plus the exterior derivative of the form with fixed parameter. -/
@[blueprint "nl_family_ext_deriv"]
theorem extDeriv_family_apply {A V F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (ρ : A × V → V [⋀^Fin m]→L[ℝ] F) (a : A) (x : V) (hρ : DifferentiableAt ℝ ρ (a, x))
    (D : A) (w : V) (v : Fin m → V) :
    extDeriv (fun q : A × V => (ρ q).compContinuousLinearMap (ContinuousLinearMap.snd ℝ A V)) (a, x)
        (Matrix.vecCons (D, w) (fun j => (0, v j))) =
      fderiv ℝ ρ (a, x) (D, 0) v + extDeriv (fun y => ρ (a, y)) x (Matrix.vecCons w v) := by
  have hc : DifferentiableAt ℝ
      (fun q : A × V => (ρ q).compContinuousLinearMap (ContinuousLinearMap.snd ℝ A V)) (a, x) := by
    let L : (V [⋀^Fin m]→L[ℝ] F) →L[ℝ] ((A × V) [⋀^Fin m]→L[ℝ] F) :=
      ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ A V)
    exact (L.differentiableAt (x := ρ (a, x))).comp (a, x) hρ
  have hs : DifferentiableAt ℝ (fun y => ρ (a, y)) x :=
    hρ.comp x ((differentiableAt_const a).prodMk differentiableAt_id)
  have hev (z : Fin m → V) (u : A × V) : fderiv ℝ (fun q => ρ q z) (a, x) u =
      fderiv ℝ ρ (a, x) u z := by
    have h := ((ContinuousAlternatingMap.apply ℝ V F z).hasFDerivAt (x := ρ (a, x))).comp (a, x)
      hρ.hasFDerivAt
    exact congrArg (fun L : A × V →L[ℝ] F => L u) (HasFDerivAt.fderiv (f := fun q => ρ q z) h)
  have hsl (z : Fin m → V) (u : V) : fderiv ℝ (fun y => ρ (a, y) z) x u =
      fderiv ℝ ρ (a, x) (0, u) z := by
    have h1 : HasFDerivAt (fun y => ρ (a, y))
        ((fderiv ℝ ρ (a, x)).comp (ContinuousLinearMap.inr ℝ A V)) x :=
      hρ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right a x)
    have h := ((ContinuousAlternatingMap.apply ℝ V F z).hasFDerivAt (x := ρ (a, x))).comp x h1
    exact congrArg (fun L : V →L[ℝ] F => L u) (HasFDerivAt.fderiv (f := fun y => ρ (a, y) z) h)
  have hr (i : Fin (m + 1)) (q : A × V) :
      (ρ q).compContinuousLinearMap (ContinuousLinearMap.snd ℝ A V)
        (i.removeNth (Matrix.vecCons (D, w) (fun j => ((0 : A), v j)))) =
      ρ q (i.removeNth (Matrix.vecCons w v)) := by
    refine congrArg (ρ q) (funext fun j => ?_)
    have h2 (l : Fin (m + 1)) :
        (Matrix.vecCons (D, w) (fun j => ((0 : A), v j)) l).2 = Matrix.vecCons w v l := by
      refine Fin.cases rfl (fun i => rfl) l
    exact h2 _
  rw [extDeriv_apply hc, extDeriv_apply hs, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hr, hev, hsl]
  have h3 : ((D, w) : A × V) = (D, 0) + (0, w) := by simp
  have h4 : (0 : Fin (m + 1)).removeNth (Matrix.vecCons w v) = v := rfl
  have h5 : fderiv ℝ ρ (a, x) (D, w) v =
      fderiv ℝ ρ (a, x) (D, 0) v + fderiv ℝ ρ (a, x) (0, w) v := by
    rw [h3, map_add]; rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, h4, h5, Fin.val_zero, pow_zero, one_smul]
  abel

end HodgeAtoms
