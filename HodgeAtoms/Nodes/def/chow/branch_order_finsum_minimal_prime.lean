module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.branch_order
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaChart.MinimalPrimeOrder
import HodgeAtoms.Nodes.«def».chow.branch_order_eq_length

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- In a reduced Noetherian local ring of dimension one, the branch order of a
fraction is the sum over the minimal primes of the orders along the branches
through those primes. -/
@[blueprint "chow_branch_order_finsum_minimal_prime"]
theorem branchOrder_eq_finsum_minimalPrimeOrd (A : Type*) [CommRing A] [IsLocalRing A]
    [_root_.IsReduced A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A] (hdim : ringKrullDim A = 1)
    (a b : nonZeroDivisors A) :
    branchOrder A a b =
      ∑ᶠ p : minimalPrimes A, Stacks.Ring.minimalPrimeOrd p
        (IsLocalization.mk' (Localization (nonZeroDivisors A)) (a : A) b)
        (isUnit_of_mul_isUnit_left (y :=
          algebraMap A (Localization (nonZeroDivisors A)) (b : A)) (by
          rw [IsLocalization.mk'_spec]
          exact IsLocalization.map_units _ a)) := by
  have hu : IsUnit (IsLocalization.mk' (Localization (nonZeroDivisors A)) (a : A) b) :=
    isUnit_of_mul_isUnit_left (y :=
      algebraMap A (Localization (nonZeroDivisors A)) (b : A)) (by
      rw [IsLocalization.mk'_spec]
      exact IsLocalization.map_units _ a)
  rw [branchOrder_eq_length, ← Stacks.Ring.ordTotalFracInt_mk' A a b hu,
    Stacks.Ring.ordTotalFracInt_eq_finsum_minimalPrimeOrd hdim _ hu]

end HodgeAtoms.Stack
