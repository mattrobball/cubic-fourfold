module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The unit of the graded cohomology ring is the class of the constant cocycle `1`. -/
@[blueprint "HodgeAtoms.singularCohomology_gOne_eq"]
theorem singularCohomology_gOne_eq.{u} (X : TopCat.{u}) (k : Type u) [CommRing k] :
    GradedMonoid.GOne.one (A := fun n : ℕ =>
        X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      X.singularCohomologyZeroOne (k := k) :=
  (TopCat.singularCohomologyZeroOne_def (k := k) X).symm

/-- The product of the graded cohomology ring is the cup product along the left unitor. -/
@[blueprint "HodgeAtoms.singularCohomology_gMul_eq"]
theorem singularCohomology_gMul_eq.{u} (X : TopCat.{u}) (k : Type u) [CommRing k] {p q : ℕ}
    (a : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    GradedMonoid.GMul.mul (A := fun n : ℕ =>
        X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) a b =
      X.singularCup k (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b :=
  (rfl)

end HodgeAtoms
