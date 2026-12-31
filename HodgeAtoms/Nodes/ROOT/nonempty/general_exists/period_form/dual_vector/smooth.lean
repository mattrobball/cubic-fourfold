module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.api
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

public section

open MvPolynomial

namespace HodgeAtoms

/-- Let the polynomial `F a` depend on a parameter `a` so that its partial derivatives are smooth
functions of `(a, x)` at a point where the gradient is not zero. Then the dual vector is a smooth
function of `(a, x)` at this point. -/
@[blueprint "nl_dual_vector_contDiffAt"]
theorem contDiffAt_dualVector_param {ι A : Type*} [Fintype ι] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {m : WithTop ℕ∞} (F : A → MvPolynomial ι ℂ) (p : A × (ι → ℂ))
    (hF : ∀ i, ContDiffAt ℝ m (fun q : A × (ι → ℂ) => eval q.2 (pderiv i (F q.1))) p)
    (hp : ∃ i, eval p.2 (pderiv i (F p.1)) ≠ 0) :
    ContDiffAt ℝ m (fun q : A × (ι → ℂ) => dualVector (F q.1) q.2) p := by
  rw [contDiffAt_pi]
  intro i
  simp only [dualVector_apply]
  have hs : ContDiffAt ℝ m
      (fun q : A × (ι → ℂ) => ∑ j, ‖eval q.2 (pderiv j (F q.1))‖ ^ 2) p :=
    ContDiffAt.sum fun j _ => (hF j).norm_sq ℝ
  have hne : ((∑ j, ‖eval p.2 (pderiv j (F p.1))‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    obtain ⟨i, hi⟩ := hp
    have : 0 < ∑ j, ‖eval p.2 (pderiv j (F p.1))‖ ^ 2 :=
      Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩
    exact_mod_cast this.ne'
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hs).inv hne).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp p (hF i))

/-- The value of a complex polynomial is a real smooth function of the point. -/
theorem contDiff_eval_real {ι : Type*} [Fintype ι] {m : WithTop ℕ∞} (P : MvPolynomial ι ℂ) :
    ContDiff ℝ m (fun x : ι → ℂ => eval x P) :=
  (AnalyticOnNhd.eval_mvPolynomial P).contDiff.restrict_scalars ℝ

/-- The dual vector of a fixed polynomial is smooth where the gradient is not zero. -/
theorem contDiffAt_dualVector {ι : Type*} [Fintype ι] {m : WithTop ℕ∞} (F : MvPolynomial ι ℂ)
    (x : ι → ℂ) (hx : ∃ i, eval x (pderiv i F) ≠ 0) : ContDiffAt ℝ m (dualVector F) x := by
  have h := contDiffAt_dualVector_param (A := ℝ) (m := m) (fun _ => F) (0, x)
    (fun i => ((contDiff_eval_real (pderiv i F)).comp contDiff_snd).contDiffAt) hx
  exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)

end HodgeAtoms
