module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

/-- Every element of the homogeneous denominator submonoid is nonzero and homogeneous. -/
theorem denominators_spec {s : MvPolynomial Bool ℂ}
    (hs : s ∈ Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}) :
    s ≠ 0 ∧ ∃ n : ℕ, s.IsHomogeneous n := by
  induction hs using Submonoid.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨one_ne_zero, 0, MvPolynomial.isHomogeneous_one Bool ℂ⟩
  | mul x y _ _ hx hy =>
    obtain ⟨hx0, dx, hdx⟩ := hx
    obtain ⟨hy0, dy, hdy⟩ := hy
    exact ⟨mul_ne_zero hx0 hy0, dx + dy, hdx.mul hdy⟩

/-- The `t`-th coefficient of the image of a parameter polynomial in the Borel loop ring is
the sum, over the monomials of the polynomial whose `z`-exponent is `t`, of the scalar
coefficient times the corresponding power of the equivariant parameter. -/
theorem coeff_borelLoopAlgebraMap (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : MvPolynomial Bool ℂ) (t : ℕ) :
    (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s).coeff t =
      ∑ m ∈ s.support.filter (fun m => m false = t),
        (s.coeff m) • (borelLambda Y ℂ) ^ (m true) := by
  classical
  have hXfalse : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
      (MvPolynomial.X false) = Polynomial.X :=
    borelLoopAlgebra_algebraMap_X_false Y
  have hXtrue : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
      (MvPolynomial.X true) = Polynomial.C (borelLambda Y ℂ) :=
    borelLoopAlgebra_algebraMap_X_true Y
  rw [Finset.sum_filter]
  conv_lhs => rw [show s = ∑ m ∈ s.support, MvPolynomial.monomial m (s.coeff m)
    from MvPolynomial.as_sum s]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprodMv : (∏ a ∈ m.support, ((MvPolynomial.X a : MvPolynomial Bool ℂ)) ^ (m a)) =
      ((MvPolynomial.X true : MvPolynomial Bool ℂ)) ^ (m true) *
        ((MvPolynomial.X false : MvPolynomial Bool ℂ)) ^ (m false) := by
    rw [← Fintype.prod_bool (fun a => ((MvPolynomial.X a : MvPolynomial Bool ℂ)) ^ (m a))]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro a _ ha
    rw [Finsupp.notMem_support_iff.mp ha]; simp
  have hmono : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (MvPolynomial.monomial m (s.coeff m)) =
      Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) (s.coeff m) *
        (borelLambda Y ℂ) ^ (m true)) * Polynomial.X ^ (m false) := by
    calc algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
          (MvPolynomial.monomial m (s.coeff m))
        = Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) (s.coeff m)) *
            ((Polynomial.C (borelLambda Y ℂ)) ^ (m true) * Polynomial.X ^ (m false)) := by
          rw [MvPolynomial.monomial_eq, map_mul, borelLoopAlgebra_algebraMap_C,
            show m.prod (fun n e => ((MvPolynomial.X n : MvPolynomial Bool ℂ)) ^ e) =
              ∏ a ∈ m.support, ((MvPolynomial.X a : MvPolynomial Bool ℂ)) ^ (m a) from rfl,
            hprodMv, map_mul, map_pow, map_pow, hXtrue, hXfalse]
      _ = Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) (s.coeff m) *
            (borelLambda Y ℂ) ^ (m true)) * Polynomial.X ^ (m false) := by
          rw [← mul_assoc, ← map_pow, ← map_mul]
  change (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
    (MvPolynomial.monomial m (s.coeff m))).coeff t = _
  rw [hmono, Polynomial.coeff_C_mul_X_pow]
  by_cases ht : t = m false
  · rw [if_pos ht, if_pos ht.symm, Algebra.smul_def]
  · rw [if_neg ht, if_neg (fun h => ht h.symm)]

end HodgeAtoms
