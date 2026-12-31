module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers

public section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- Borel cup product in terms of the singular cup product on the common finite model,
with both factors transported along the stability equivalences. -/
theorem borelCup_apply (R : Type u) [CommRing R] (Y : Type u)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (p q : ℕ)
    (a : borelCohomology (ModuleCat.of R R) Y p)
    (b : borelCohomology (ModuleCat.of R R) Y q) :
    borelCup R Y p q a b =
      (borelApproximation Y (p + q)).singularCup R (λ_ (ModuleCat.of R R)).inv
        (λ_ (ModuleCat.of R R)).hom p q (p + q) rfl
          ((borelStabilityEquiv (ModuleCat.of R R) Y p (p + q)
            (Nat.le_add_right p q)).symm a)
          ((borelStabilityEquiv (ModuleCat.of R R) Y q (p + q)
            (Nat.le_add_left q p)).symm b) := by
  rfl

/-- The stability equivalence is the map induced by the finite model inclusion. -/
theorem borelStabilityEquiv_apply (R : Type u) [CommRing R] (M : ModuleCat.{u} R) (Y : Type u)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (k n : ℕ) (hkn : k ≤ n)
    (x : (borelApproximation Y n).singularCohomology (ModuleCat.of R R) R M k) :
    (borelStabilityEquiv M Y k n hkn) x =
      (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (finiteModelInclusion Y k n hkn) k).hom x := by
  rfl

/-- The graded multiplication in the Borel cohomology ring is the Borel cup product. -/
theorem borelCohomologyGRing_mul (R : Type) [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {p q : ℕ}
    (a : borelCohomology (ModuleCat.of R R) Y p)
    (b : borelCohomology (ModuleCat.of R R) Y q) :
    GradedMonoid.GMul.mul
        (A := fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) a b =
      borelCup R Y p q a b := by
  rfl

/-- The unit of the Borel cohomology ring is the unit class of the zeroth finite model. -/
theorem borelCohomologyGRing_one (R : Type) [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    GradedMonoid.GOne.one (A := fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) =
      (borelApproximation Y 0).singularCohomologyZeroOne (k := R) := by
  rfl

end HodgeAtoms
