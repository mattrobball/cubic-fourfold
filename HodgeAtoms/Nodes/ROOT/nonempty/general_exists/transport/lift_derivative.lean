module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.weight
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

public section

open MvPolynomial Projectivization

namespace HodgeAtoms

/-- **The equation along a horizontal lift.** Let `F` be homogeneous of degree `d + 1` with gradient
not zero at `y`, let `G` be a polynomial and `y'` a vector with the same image in the tangent space
of projective space as `-(G y) N`, where `N` is the dual vector of `F` at `y`. Then
`y' + (G y) N` is a multiple `l y` of `y`, and `G y + dF (y') = l (d + 1) F y`. -/
@[blueprint "nl_lift_derivative"]
theorem exists_multiple_of_mfderivMk_eq {n d : ℕ} {F G : MvPolynomial (Fin (n + 1)) ℂ}
    (hF : F.IsHomogeneous (d + 1)) {y y' : Fin (n + 1) → ℂ} (hy : y ≠ 0)
    (hgrad : ∃ i, eval y (pderiv i F) ≠ 0)
    (h : mfderivMk y y' = mfderivMk y (-(eval y G) • dualVector F y)) :
    ∃ l : ℂ, y' + eval y G • dualVector F y = l • y ∧
      eval y G + ∑ i, eval y (pderiv i F) * y' i = l * (d + 1 : ℕ) * eval y F := by
  have hker : y' + eval y G • dualVector F y ∈ (mfderivMk y).ker := by
    have h2 : mfderivMk y (y' - -(eval y G) • dualVector F y) = 0 := by
      rw [map_sub, h, sub_self]
    have h3 : y' - -(eval y G) • dualVector F y = y' + eval y G • dualVector F y := by
      rw [neg_smul, sub_neg_eq_add]
    rw [h3] at h2
    exact h2
  rw [ker_mfderivMk hy, Submodule.mem_span_singleton] at hker
  obtain ⟨l, hl⟩ := hker
  refine ⟨l, hl.symm, ?_⟩
  have hsum := sum_pderiv_mul_dualVector F y hgrad
  have heuler : ∑ i, y i * eval y (pderiv i F) = (d + 1 : ℕ) * eval y F := by
    have := congrArg (eval y) hF.sum_X_mul_pderiv
    simpa using this
  have hy' (i : Fin (n + 1)) : y' i = l * y i - eval y G * dualVector F y i := by
    have := congrFun hl i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this
    rw [this]
    ring
  calc eval y G + ∑ i, eval y (pderiv i F) * y' i
      = eval y G + (l * ∑ i, y i * eval y (pderiv i F) -
          eval y G * ∑ i, eval y (pderiv i F) * dualVector F y i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hy' i]; ring
    _ = l * (d + 1 : ℕ) * eval y F := by rw [hsum, heuler]; ring

end HodgeAtoms
