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
`−λ` is injective: under the polynomial presentation it is multiplication by
the polynomial variable up to sign. -/
@[blueprint "borel_lambda_neg_mul_injective"]
theorem borelLambdaNeg_mul_injective
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    Function.Injective (fun x : BorelCohomologyRing F ℂ => -borelLambda F ℂ * x) := by
  have hspec := borelTrivialActionPolynomialEquiv_spec F htriv
  have hunit : IsUnit (-Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X]
    exact isUnit_one.neg
  have hinj : Function.Injective
      ((-Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ)) * ·) := by
    intro x y hxy
    change (-Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ)) * x =
      (-Polynomial.X : Polynomial (OrdinaryCohomologyRing F ℂ)) * y at hxy
    refine sub_eq_zero.mp ((Polynomial.isUnit_leadingCoeff_mul_right_eq_zero_iff hunit).1 ?_)
    rw [mul_sub, hxy, sub_self]
  intro x y hxy
  apply EquivLike.injective (borelTrivialActionPolynomialEquiv F htriv).symm
  have hlam : (borelTrivialActionPolynomialEquiv F htriv).symm (borelLambda F ℂ) =
      Polynomial.X := by
    rw [← hspec.2]
    exact RingEquiv.symm_apply_apply _ _
  have key : ∀ z : BorelCohomologyRing F ℂ,
      (borelTrivialActionPolynomialEquiv F htriv).symm (-borelLambda F ℂ * z) =
        (-Polynomial.X) * (borelTrivialActionPolynomialEquiv F htriv).symm z := by
    intro z
    rw [map_mul, map_neg, hlam]
  have h2 := congrArg (borelTrivialActionPolynomialEquiv F htriv).symm hxy
  rw [key x, key y] at h2
  exact hinj h2

end HodgeAtoms
