module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Analysis.Calculus.ContDiff.Prod

public section

open MvPolynomial
open scoped ContDiff

namespace HodgeAtoms

/-- The contraction of a smooth family of alternating maps with a smooth family of vectors is
smooth. -/
theorem contDiffAt_curryLeft {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : WithTop ℕ∞} {n : ℕ} {f : P → E [⋀^Fin (n + 1)]→L[ℝ] G} {v : P → E} {p : P}
    (hf : ContDiffAt ℝ m f p) (hv : ContDiffAt ℝ m v p) :
    ContDiffAt ℝ m (fun q => (f q).curryLeft (v q)) p := by
  have h : ContDiff ℝ m (fun g : E [⋀^Fin (n + 1)]→L[ℝ] G => g.curryLeft) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin (n + 1)]→L[ℝ] G)
      (F := E →L[ℝ] E [⋀^Fin n]→L[ℝ] G)
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := G)
        (n := n)).toContinuousLinearMap
  exact (h.contDiffAt.comp p hf).clm_apply hv

/-- **The period lift is smooth in the polynomial and the point together.** Let the polynomial `F a`
depend on a parameter `a` so that its partial derivatives are smooth functions of `(a, x)` at a point
where the gradient is not zero. Then the period lift is a smooth function of `(a, x)` there. -/
@[blueprint "nl_period_lift_contDiffAt"]
theorem contDiffAt_periodLift_param {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : ℕ}
    (F : A → MvPolynomial (Fin (n + 2)) ℂ) (p : A × (Fin (n + 2) → ℂ))
    (hF : ∀ i, ContDiffAt ℝ ∞
      (fun q : A × (Fin (n + 2) → ℂ) => eval q.2 (pderiv i (F q.1))) p)
    (hp : ∃ i, eval p.2 (pderiv i (F p.1)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : A × (Fin (n + 2) → ℂ) => periodLift (F q.1) q.2) p := by
  have hN := contDiffAt_dualVector_param F p hF hp
  have hω : ContDiffAt ℝ ∞ (fun q : A × (Fin (n + 2) → ℂ) =>
      (complexDetForm (n + 2)).curryLeft (dualVector (F q.1) q.2)) p :=
    (complexDetForm (n + 2)).curryLeft.contDiff.contDiffAt.comp p hN
  have hθ : ContDiffAt ℝ ∞ (fun q : A × (Fin (n + 2) → ℂ) =>
      extDeriv (fun y => (complexDetForm (n + 2)).curryLeft (dualVector (F q.1) y)) q.2) p :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin (n + 2) → ℂ) ℂ).contDiff.contDiffAt.comp
      p (ContDiffAt.fderiv_slice (p := p.1) (x := p.2) hω (by simp))
  simp only [periodLift_eq]
  exact contDiffAt_curryLeft
    (((contDiffAt_curryLeft hθ hN).sub
      ((contDiffAt_curryLeft hθ (hN.const_smul Complex.I)).const_smul Complex.I)).const_smul
        (1 / 2 : ℂ)) contDiffAt_snd

/-- For a finite linear combination of fixed polynomials, the partial derivatives are smooth
functions of the coefficients and the point together. -/
theorem contDiff_eval_pderiv_sum {ι J : Type*} [Fintype ι] [Fintype J] {m : WithTop ℕ∞}
    (P : J → MvPolynomial ι ℂ) (i : ι) :
    ContDiff ℝ m (fun q : (J → ℂ) × (ι → ℂ) => eval q.2 (pderiv i (∑ j, q.1 j • P j))) := by
  simp only [map_sum, Derivation.map_smul, smul_eval]
  refine ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ m (fun q : (J → ℂ) × (ι → ℂ) => q.1 j) :=
    contDiff_pi.mp (contDiff_fst (E := J → ℂ) (F := ι → ℂ)) j
  have h2 : ContDiff ℝ m (fun q : (J → ℂ) × (ι → ℂ) => eval q.2 (pderiv i (P j))) :=
    (contDiff_eval_real (pderiv i (P j))).comp contDiff_snd
  exact h1.mul h2

end HodgeAtoms
