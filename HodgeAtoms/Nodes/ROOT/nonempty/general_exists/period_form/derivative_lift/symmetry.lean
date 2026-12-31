module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.UnitaryGroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.unitary
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.unitary.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

open MvPolynomial Matrix Filter
open scoped Topology ContDiff

namespace HodgeAtoms

/-- If the gradient of `F` at `x` is not zero, then the gradient of `F + t G` at `x` is not zero for
real `t` near `0`. -/
theorem eventually_exists_pderiv_add_smul_ne {n : ℕ} {F : MvPolynomial (Fin n) ℂ}
    (G : MvPolynomial (Fin n) ℂ) {x : Fin n → ℂ} (hx : ∃ i, eval x (pderiv i F) ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ i, eval x (pderiv i (F + (t : ℂ) • G)) ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  have hc : Continuous fun t : ℝ => eval x (pderiv i (F + (t : ℂ) • G)) := by
    simp only [map_add, Derivation.map_smul, smul_eval]
    fun_prop
  have h := hc.continuousAt.eventually_ne (x := (0 : ℝ)) (y := 0) (by simpa using hi)
  exact h.mono fun t ht => ⟨i, ht⟩

/-- **The lift of the derivative form is real linear in the direction.** -/
theorem periodDerivativeLift_add_smul {n : ℕ} (F G G' : MvPolynomial (Fin (n + 2)) ℂ)
    {x : Fin (n + 2) → ℂ} (hx : ∃ i, eval x (pderiv i F) ≠ 0) (a b : ℝ)
    (v : Fin n → Fin (n + 2) → ℂ) :
    periodDerivativeLift F ((a : ℂ) • G + (b : ℂ) • G') x v =
      a * periodDerivativeLift F G x v + b * periodDerivativeLift F G' x v := by
  -- the period lift depends smoothly on two real parameters
  let H : ℝ × ℝ → MvPolynomial (Fin (n + 2)) ℂ := fun s => F + ((s.1 : ℂ) • G + (s.2 : ℂ) • G')
  have hH : ContDiffAt ℝ ∞ (fun s : ℝ × ℝ => periodLift (H s) x) 0 := by
    have h1 := contDiffAt_periodLift_param H ((0 : ℝ × ℝ), x) (fun i => ContDiff.contDiffAt (by
      simp only [H, map_add, Derivation.map_smul, smul_eval]
      have h0 (P : MvPolynomial (Fin (n + 2)) ℂ) :
          ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (Fin (n + 2) → ℂ) => eval q.2 P) :=
        (contDiff_eval_real P).comp contDiff_snd
      have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (Fin (n + 2) → ℂ) => (q.1.1 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
      have h3 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × (Fin (n + 2) → ℂ) => (q.1.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
      exact (h0 _).add ((h2.mul (h0 _)).add (h3.mul (h0 _))))) (by simpa [H] using hx)
    exact h1.comp (0 : ℝ × ℝ) (contDiffAt_id.prodMk contDiffAt_const)
  have hd := (hH.differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (fun s : ℝ × ℝ => periodLift (H s) x) 0 with hL
  have hline (r s : ℝ) : HasDerivAt (fun t : ℝ => periodLift (H (t * r, t * s)) x v)
      (L (r, s) v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ((t * r, t * s) : ℝ × ℝ)) (r, s) 0 :=
      (hasDerivAt_mul_const r).prodMk (hasDerivAt_mul_const s)
    have h0 : (((0 : ℝ) * r, (0 : ℝ) * s) : ℝ × ℝ) = 0 := by simp
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => ((t * r, t * s) : ℝ × ℝ))
      (l := fun s : ℝ × ℝ => periodLift (H s) x) (by rw [h0]; exact hd) h1
    exact ((ContinuousAlternatingMap.apply ℝ (Fin (n + 2) → ℂ) ℂ v).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) h2
  have h1 : deriv (fun t : ℝ => periodLift (F + (t : ℂ) • ((a : ℂ) • G + (b : ℂ) • G')) x v) 0 =
      L (a, b) v := by
    refine ((hline a b).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv
    simp [H, smul_smul, smul_add]
  have h2 : deriv (fun t : ℝ => periodLift (F + (t : ℂ) • G) x v) 0 = L (1, 0) v := by
    refine ((hline 1 0).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv
    simp [H]
  have h3 : deriv (fun t : ℝ => periodLift (F + (t : ℂ) • G') x v) 0 = L (0, 1) v := by
    refine ((hline 0 1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).deriv
    simp [H]
  have h4 : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h5 (w : Fin (n + 2) → ℂ) : extDeriv (periodLift F) x (vecCons w v) =
      (extDeriv (periodLift F) x).curryLeft w v := rfl
  have h6 : -(eval x ((a : ℂ) • G + (b : ℂ) • G')) • dualVector F x =
      a • (-(eval x G) • dualVector F x) + b • (-(eval x G') • dualVector F x) := by
    have h7 : eval x ((a : ℂ) • G + (b : ℂ) • G') = a * eval x G + b * eval x G' := by
      rw [map_add, smul_eval, smul_eval]
    funext i
    rw [h7]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have h8 (T : (Fin (n + 2) → ℂ) →L[ℝ] (Fin (n + 2) → ℂ) [⋀^Fin n]→L[ℝ] ℂ) (w w' : Fin (n + 2) → ℂ) :
      T (a • w + b • w') v = a * T w v + b * T w' v := by
    rw [T.map_add, T.map_smul, T.map_smul]
    simp
  have h9 : (a • L (1, 0) + b • L (0, 1)) v = a * L (1, 0) v + b * L (0, 1) v := by simp
  rw [periodDerivativeLift_def, periodDerivativeLift_def, periodDerivativeLift_def, h1, h2, h3, h4,
    h6, h5, h5, h5, h8, h9]
  ring

/-- **Unitary symmetry of the lift of the derivative form.** Let the unitary matrix `A` keep the
homogeneous polynomial `F`. The lift for the direction `G`, at `A x` on the vectors `A v j`, is
`det A` times the lift for the direction `G ∘ A`, at `x` on the vectors `v j`. -/
@[blueprint "nl_period_derivative_lift_unitary"]
theorem periodDerivativeLift_unitary {k d : ℕ}
    {A : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ}
    (hA : A ∈ unitaryGroup (Fin (k + 1 + 2)) ℂ) {F G : MvPolynomial (Fin (k + 1 + 2)) ℂ}
    (hF : F.IsHomogeneous (d + 1)) (hG : G.IsHomogeneous (d + 1))
    (hFA : aeval (fun i => ∑ j, C (A i j) * X j) F = F) (x : Fin (k + 1 + 2) → ℂ)
    (hx : ∃ i, eval (A *ᵥ x) (pderiv i F) ≠ 0) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
    periodDerivativeLift F G (A *ᵥ x) (fun j => A *ᵥ v j) =
      A.det * periodDerivativeLift F (aeval (fun i => ∑ j, C (A i j) * X j) G) x v := by
  let L : (Fin (k + 1 + 2) → ℂ) →L[ℝ] (Fin (k + 1 + 2) → ℂ) :=
    LinearMap.toContinuousLinearMap (A.mulVecLin.restrictScalars ℝ)
  have hL (w : Fin (k + 1 + 2) → ℂ) : L w = A *ᵥ w := rfl
  have h1 : deriv (fun t : ℝ => periodLift (F + (t : ℂ) • G) (A *ᵥ x) (fun j => A *ᵥ v j)) 0 =
      A.det * deriv (fun t : ℝ => periodLift
        (F + (t : ℂ) • aeval (fun i => ∑ j, C (A i j) * X j) G) x v) 0 := by
    rw [← deriv_const_mul_field]
    refine EventuallyEq.deriv_eq ((eventually_exists_pderiv_add_smul_ne G hx).mono fun t ht => ?_)
    refine (periodLift_unitary hA (hF.add ?_) x ht v).trans ?_
    · rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin (k + 1 + 2)) (t : ℂ)).mul hG
    · rw [map_add, map_smul, hFA]
  have hxc (y : Fin (k + 1 + 2) → ℂ) (hy : ∃ i, eval y (pderiv i F) ≠ 0) :
      DifferentiableAt ℝ (periodLift F) y := by
    have h := contDiffAt_periodLift_param (A := ℝ) (fun _ => F) (0, y)
      (fun i => ((contDiff_eval_real (pderiv i F)).comp contDiff_snd).contDiffAt) hy
    exact (h.comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hdx : DifferentiableAt ℝ (periodLift F) x := by
    have h := exists_pderiv_ne_linearChange hA hx
    rw [hFA] at h
    exact hxc x h
  have hsm (w : Fin (k + 1 + 1) → Fin (k + 1 + 2) → ℂ) :
      extDeriv (fun y => A.det • periodLift F y) x w = A.det * extDeriv (periodLift F) x w := by
    refine (extDeriv_apply (show DifferentiableAt ℝ (fun y => A.det • periodLift F y) x from
      hdx.const_smul A.det) w).trans ?_
    rw [extDeriv_apply hdx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : DifferentiableAt ℝ (fun y => periodLift F y (i.removeNth w)) x :=
      ((ContinuousAlternatingMap.apply ℝ (Fin (k + 1 + 2) → ℂ) ℂ
        (i.removeNth w)).differentiableAt).comp x hdx
    have hf : fderiv ℝ (fun y => (A.det • periodLift F y) (i.removeNth w)) x =
        A.det • fderiv ℝ (fun y => periodLift F y (i.removeNth w)) x :=
      fderiv_const_mul hg A.det
    rw [hf]
    exact smul_comm _ A.det _
  have hev : (fun y => (periodLift F (L y)).compContinuousLinearMap L) =ᶠ[𝓝 x]
      fun y => A.det • periodLift F y := by
    obtain ⟨i, hi⟩ := hx
    have hc : Continuous fun y : Fin (k + 1 + 2) → ℂ => eval (A *ᵥ y) (pderiv i F) :=
      (contDiff_eval_real (m := 0) (pderiv i F)).continuous.comp L.continuous
    filter_upwards [hc.continuousAt.eventually_ne hi] with y hy
    ext w
    have h := periodLift_unitary hA hF y ⟨i, hy⟩ w
    rw [hFA] at h
    exact h
  have hd : DifferentiableAt ℝ (periodLift F) (L x) := hxc _ hx
  have h2 (w : Fin (k + 1 + 1) → Fin (k + 1 + 2) → ℂ) :
      extDeriv (periodLift F) (A *ᵥ x) (fun j => A *ᵥ w j) =
        A.det * extDeriv (periodLift F) x w := by
    have h3 := ContinuousLinearMap.extDeriv_pullback L (x := x) hd
    rw [hev.extDeriv_eq] at h3
    exact (congrArg (fun T => T w) h3).symm.trans (hsm w)
  have h4 : vecCons (-(eval (A *ᵥ x) G) • dualVector F (A *ᵥ x)) (fun j => A *ᵥ v j) =
      fun j => A *ᵥ (vecCons (-(eval x (aeval (fun i => ∑ j, C (A i j) * X j) G)) •
        dualVector F x) v) j := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [cons_val_zero, cons_val_zero, mulVec_smul, dualVector_unitary hA, hFA, eval_linearChange]
    · rw [cons_val_succ, cons_val_succ]
  rw [periodDerivativeLift_def, periodDerivativeLift_def, h1, h4, h2]
  ring

end HodgeAtoms
