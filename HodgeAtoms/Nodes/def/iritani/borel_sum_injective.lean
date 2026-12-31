module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import Mathlib.Algebra.Polynomial.Monic
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

public section

open CategoryTheory

namespace HodgeAtoms

/-- On the Borel cohomology ring of a trivial `ℂˣ`-space, multiplication by
the polynomial `Σᵢ O(cᵢ)(−λ)^(r−i)` with `c₀ = 1` is injective: under the
polynomial presentation it is ±a monic polynomial of degree `r` in the
variable, and multiplication by such a polynomial is injective. -/
@[blueprint "borel_trivial_sum_mul_injective"]
theorem borelTrivialSum_mul_injective
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (r : ℕ) (c : Fin (r + 1) → OrdinaryCohomologyRing F ℂ) (hc0 : c 0 = 1) :
    Function.Injective (fun x : BorelCohomologyRing F ℂ =>
      (∑ a : Fin (r + 1), ordinaryToBorelCohomology F htriv (c a) *
        (-borelLambda F ℂ) ^ (r - a.val)) * x) := by
  have hspec := borelTrivialActionPolynomialEquiv_spec F htriv
  let P : Polynomial (OrdinaryCohomologyRing F ℂ) :=
    ∑ a : Fin (r + 1), Polynomial.C (c a) * (-Polynomial.X) ^ (r - a.val)
  have hpow : ∀ k : ℕ, (-Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ)) ^ k =
      Polynomial.C ((-1 : OrdinaryCohomologyRing F ℂ) ^ k) * Polynomial.X ^ k := by
    intro k
    have hX : (-Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ)) =
        Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ) * Polynomial.X := by
      rw [show Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ) =
        (-1 : Polynomial (OrdinaryCohomologyRing F ℂ)) by rw [map_neg, Polynomial.C_1]]
      exact (neg_one_mul (Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ))).symm
    have hcomm : Commute (Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ))
        (Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ)) := by
      show Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ) * Polynomial.X =
        Polynomial.X * Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ)
      have e1 : Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ) * Polynomial.X =
          Polynomial.monomial 1 (-1 : OrdinaryCohomologyRing F ℂ) := by
        calc Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ) * Polynomial.X =
              Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ) * Polynomial.X ^ 1 := by
              rw [pow_one]
          _ = Polynomial.monomial 1 (-1 : OrdinaryCohomologyRing F ℂ) :=
              Polynomial.C_mul_X_pow_eq_monomial
      rw [e1, Polynomial.X_mul_C]
      exact e1.symm
    calc (-Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ)) ^ k =
          (Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ) * Polynomial.X) ^ k := by rw [hX]
      _ = (Polynomial.C (-1 : OrdinaryCohomologyRing F ℂ)) ^ k * Polynomial.X ^ k :=
          hcomm.mul_pow k
      _ = Polynomial.C ((-1 : OrdinaryCohomologyRing F ℂ) ^ k) * Polynomial.X ^ k := by
          rw [← map_pow]
  have hterm : ∀ (a : Fin (r + 1)) (i : ℕ),
      (Polynomial.C (c a) * (-Polynomial.X) ^ (r - a.val)).coeff i =
        if i = r - a.val then c a * (-1 : OrdinaryCohomologyRing F ℂ) ^ (r - a.val) else 0 := by
    intro a i
    rw [hpow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  have hcoeff_r : P.coeff r = (-1 : OrdinaryCohomologyRing F ℂ) ^ r := by
    rw [Polynomial.finsetSum_coeff]
    refine (Finset.sum_eq_single (0 : Fin (r + 1)) ?_ ?_).trans ?_
    · intro a _ ha0
      rw [hterm]
      have hav : a.val ≠ 0 := fun hv => ha0 (Fin.ext hv)
      have hlt := a.isLt
      rw [if_neg (by omega : ¬ r = r - a.val)]
    · intro h0mem
      simp at h0mem
    · rw [hterm]
      simp [hc0]
  have hcoeff_gt : ∀ n : ℕ, r < n → P.coeff n = 0 := by
    intro n hn
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro a _
    rw [hterm, if_neg (by have hle := Nat.sub_le r a.val; omega : ¬ n = r - a.val)]
  have hunit : IsUnit P.leadingCoeff := by
    by_cases hcr : P.coeff r ≠ 0
    · have hdeg : P.natDegree = r :=
        le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
          (Polynomial.le_natDegree_of_ne_zero hcr)
      show IsUnit (P.coeff P.natDegree)
      rw [hdeg, hcoeff_r]
      exact (show IsUnit (-1 : OrdinaryCohomologyRing F ℂ) from isUnit_one.neg).pow r
    · have hneg : (-1 : OrdinaryCohomologyRing F ℂ) ^ r = 0 := by
        rw [← hcoeff_r]
        exact not_ne_iff.mp hcr
      have h10 : (1 : OrdinaryCohomologyRing F ℂ) = 0 := by
        have hu : IsUnit ((-1 : OrdinaryCohomologyRing F ℂ) ^ r) :=
          (show IsUnit (-1 : OrdinaryCohomologyRing F ℂ) from isUnit_one.neg).pow r
        by_cases hnt : Nontrivial (OrdinaryCohomologyRing F ℂ)
        · exact absurd hneg hu.ne_zero
        · rw [not_nontrivial_iff_subsingleton] at hnt
          exact Subsingleton.elim _ _
      have hAz : ∀ a : OrdinaryCohomologyRing F ℂ, a = 0 := by
        intro a
        calc a = a * 1 := (mul_one a).symm
          _ = 0 := by rw [h10, mul_zero]
      have hP0 : P = 0 := by
        apply Polynomial.ext
        intro n
        simp only [Polynomial.coeff_zero]
        exact hAz _
      rw [hP0, Polynomial.leadingCoeff_zero, show (0 : OrdinaryCohomologyRing F ℂ) = 1 from h10.symm]
      exact isUnit_one
  have hinj : Function.Injective (P * ·) := by
    intro x y hxy
    change P * x = P * y at hxy
    refine sub_eq_zero.mp ((Polynomial.isUnit_leadingCoeff_mul_right_eq_zero_iff hunit).1 ?_)
    rw [mul_sub, hxy, sub_self]
  have he : borelTrivialActionPolynomialEquiv F htriv P =
      ∑ a : Fin (r + 1), ordinaryToBorelCohomology F htriv (c a) *
        (-borelLambda F ℂ) ^ (r - a.val) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, map_pow, hspec.1, map_neg, hspec.2]
  intro x y hxy
  apply EquivLike.injective (borelTrivialActionPolynomialEquiv F htriv).symm
  have key : ∀ z : BorelCohomologyRing F ℂ,
      (borelTrivialActionPolynomialEquiv F htriv).symm
          ((∑ a : Fin (r + 1), ordinaryToBorelCohomology F htriv (c a) *
            (-borelLambda F ℂ) ^ (r - a.val)) * z) =
        P * (borelTrivialActionPolynomialEquiv F htriv).symm z := by
    intro z
    rw [map_mul, ← he]
    simp
  have h2 := congrArg (borelTrivialActionPolynomialEquiv F htriv).symm hxy
  rw [key x, key y] at h2
  exact hinj h2

end HodgeAtoms
