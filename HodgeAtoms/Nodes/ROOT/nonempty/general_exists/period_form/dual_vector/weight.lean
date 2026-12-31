module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Normed.Lp.PiLp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv

public section

open MvPolynomial

namespace HodgeAtoms

/-- Where the gradient of `F` is not zero, the derivative of `F` is `1` on the dual vector. -/
theorem sum_pderiv_mul_dualVector {ι : Type*} [Fintype ι] (F : MvPolynomial ι ℂ) (x : ι → ℂ)
    (hx : ∃ i, eval x (pderiv i F) ≠ 0) :
    ∑ i, eval x (pderiv i F) * dualVector F x i = 1 := by
  have hne : ((∑ j, ‖eval x (pderiv j F)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    obtain ⟨i, hi⟩ := hx
    have : 0 < ∑ j, ‖eval x (pderiv j F)‖ ^ 2 :=
      Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩
    exact_mod_cast this.ne'
  have h (i : ι) : eval x (pderiv i F) * dualVector F x i =
      ((∑ j, ‖eval x (pderiv j F)‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖eval x (pderiv i F)‖ ^ 2 : ℝ) : ℂ) := by
    rw [dualVector_apply, mul_left_comm]
    congr 1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, ← Complex.ofReal_sum,
    inv_mul_cancel₀ hne]

/-- For a homogeneous polynomial of degree `d + 1`, the dual vector is homogeneous of degree `-d`:
it is multiplied by `c⁻ᵈ` when the point is multiplied by `c`. -/
theorem dualVector_smul {ι : Type*} [Fintype ι] {F : MvPolynomial ι ℂ} {d : ℕ}
    (hF : F.IsHomogeneous (d + 1)) {c : ℂ} (hc : c ≠ 0) (x : ι → ℂ) :
    dualVector F (c • x) = (c ^ d)⁻¹ • dualVector F x := by
  have he (i : ι) : eval (c • x) (pderiv i F) = c ^ d * eval x (pderiv i F) := by
    simpa using (hF.pderiv (i := i)).eval_smul c x
  funext i
  rw [Pi.smul_apply, smul_eq_mul, dualVector_apply, dualVector_apply]
  simp only [he, norm_mul, mul_pow, ← Finset.mul_sum, star_mul', Complex.ofReal_mul, mul_inv]
  have hcd : c ^ d ≠ 0 := pow_ne_zero d hc
  have hn : ((‖c ^ d‖ ^ 2 : ℝ) : ℂ) = c ^ d * star (c ^ d) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hs : star (c ^ d) ≠ 0 := star_ne_zero.mpr hcd
  rw [hn]
  field_simp

/-- For a homogeneous polynomial of degree `d + 1`, the derivative of the dual vector field at `x`
in the direction `x` is `-d` times the dual vector (Euler's identity). -/
@[blueprint "nl_dual_vector_euler"]
theorem fderiv_dualVector_self {ι : Type*} [Fintype ι] {F : MvPolynomial ι ℂ} {d : ℕ}
    (hF : F.IsHomogeneous (d + 1)) (x : ι → ℂ) (hx : ∃ i, eval x (pderiv i F) ≠ 0) :
    fderiv ℝ (dualVector F) x x = (-(d : ℂ)) • dualVector F x := by
  have hD : HasFDerivAt (dualVector F) (fderiv ℝ (dualVector F) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((contDiffAt_dualVector (m := 1) F x hx).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => dualVector F (t • x)) (fderiv ℝ (dualVector F) x x) 1 :=
    hD.comp_hasDerivAt 1 hline
  have hp : HasDerivAt (fun t : ℝ => (((t : ℂ) ^ d)⁻¹ : ℂ)) (-(d : ℂ)) 1 := by
    have hz : HasDerivAt (fun z : ℂ => (z ^ d)⁻¹) (-(d : ℂ)) ((1 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow d).fun_inv (by simp)
    exact hz.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => dualVector F (t • x)) ((-(d : ℂ)) • dualVector F x) 1 := by
    refine (hp.smul_const (dualVector F x)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℝ))] with t ht
    have : t • x = (t : ℂ) • x := by
      funext i
      simp
    rw [this, dualVector_smul hF (by exact_mod_cast ht)]
  exact h1.unique h2

end HodgeAtoms
