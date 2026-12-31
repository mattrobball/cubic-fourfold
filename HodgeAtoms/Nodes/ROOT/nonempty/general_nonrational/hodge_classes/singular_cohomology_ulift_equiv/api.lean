module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv

public section

namespace HodgeAtoms

/-- The canonical linear equivalence from singular cohomology with `ULift ℤ` coefficients to
singular cohomology with `ℤ` coefficients sends a class to its image under the degree-`k`
homology map induced by the ULift singular-cochain isomorphism. -/
theorem singularCohomologyULiftEquiv_apply (R : Type) [CommRing R] (X : TopCat.{0}) (k : ℕ)
    (x : X.singularCohomology (ModuleCat.of R (ULift.{0} R)) R (ModuleCat.of R (ULift.{0} R)) k) :
    singularCohomologyULiftEquiv R X k x =
      (HomologicalComplex.homologyMap (singularCochainULiftIso R X).1.hom k).hom x := by
  rfl

end HodgeAtoms
