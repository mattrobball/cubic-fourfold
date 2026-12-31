module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Normed.Lp.PiLp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.weight
import TauCeti.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv

public section

open MvPolynomial

namespace HodgeAtoms

variable {ι : Type*} [Fintype ι] {F : MvPolynomial ι ℂ} {d : ℕ}

/-- For `F` homogeneous of degree `d + 1`, the derivative of the dual vector field at `c x` in the
direction `c v` is `c⁻ᵈ` times its derivative at `x` in the direction `v`. -/
@[blueprint "nl_dual_vector_deriv_scale"]
theorem fderiv_dualVector_smul (hF : F.IsHomogeneous (d + 1)) {c : ℂ} (hc : c ≠ 0) (x v : ι → ℂ) :
    fderiv ℝ (dualVector F) (c • x) (c • v) = (c ^ d)⁻¹ • fderiv ℝ (dualVector F) x v := by
  have h : (fun y => dualVector F (c • y)) = (c ^ d)⁻¹ • dualVector F :=
    funext fun y => dualVector_smul hF hc y
  rw [← TauCeti.fderiv_comp_smul_apply, h, fderiv_const_smul_field]
  rfl

/-- For `F` homogeneous of degree `d + 1`, the derivative of the dual vector field at `x` in the
direction `c x`, for a complex number `c`, is `-d c` times the dual vector. -/
theorem fderiv_dualVector_complex_smul_self (hF : F.IsHomogeneous (d + 1)) (x : ι → ℂ)
    (hx : ∃ i, eval x (pderiv i F) ≠ 0) (c : ℂ) :
    fderiv ℝ (dualVector F) x (c • x) = (-((d : ℂ) * c)) • dualVector F x := by
  have hs0 : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c
  have hs : HasDerivAt (fun t : ℝ => 1 + (t : ℂ) * c) c 0 := hs0.const_add 1
  have hline : HasDerivAt (fun t : ℝ => (1 + (t : ℂ) * c) • x) (c • x) 0 := hs.smul_const x
  have hD : HasFDerivAt (dualVector F) (fderiv ℝ (dualVector F) x)
      ((1 + ((0 : ℝ) : ℂ) * c) • x) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero, one_smul]
    exact ((contDiffAt_dualVector (m := 1) F x hx).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => dualVector F ((1 + (t : ℂ) * c) • x))
      (fderiv ℝ (dualVector F) x (c • x)) 0 := hD.comp_hasDerivAt 0 hline
  have hp : HasDerivAt (fun t : ℝ => ((1 + (t : ℂ) * c) ^ d)⁻¹) (-((d : ℂ) * c)) 0 := by
    simpa using (hs.fun_pow d).fun_inv (by simp)
  refine h1.unique ((hp.smul_const (dualVector F x)).congr_of_eventuallyEq ?_)
  have hne : ∀ᶠ t : ℝ in nhds 0, 1 + (t : ℂ) * c ≠ 0 :=
    hs.continuousAt.eventually_ne (by simp)
  filter_upwards [hne] with t ht using dualVector_smul hF ht x

end HodgeAtoms
