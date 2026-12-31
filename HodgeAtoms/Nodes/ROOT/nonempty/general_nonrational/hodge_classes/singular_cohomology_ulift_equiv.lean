module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- For a commutative ring `R`, singular cohomology with lifted coefficients `ULift R` is
canonically `R`-linearly isomorphic to singular cohomology with plain coefficients `R`. -/
@[blueprint "singular_cohomology_ulift_equiv"]
noncomputable def singularCohomologyULiftEquiv (R : Type) [CommRing R] (X : TopCat.{0}) (k : ℕ) :
    (X.singularCohomology (ModuleCat.of R (ULift.{0} R)) R (ModuleCat.of R (ULift.{0} R)) k) ≃ₗ[R]
      (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) k).mapIso
    (singularCochainULiftIso R X).1).toLinearEquiv

end HodgeAtoms
