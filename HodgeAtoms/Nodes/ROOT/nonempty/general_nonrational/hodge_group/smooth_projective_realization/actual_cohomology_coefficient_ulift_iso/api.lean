module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The coefficient comparison on singular cohomology is induced by the coefficient comparison
on singular cochains of the space of complex points. -/
theorem actualComplexPointSingularCohomologyULiftIso_eq_mapIso
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (k : Type) [Field k] (n : ℕ) :
    actualComplexPointSingularCohomologyULiftIso X k n =
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k (TopCat.of (ComplexPoint X))).1 := by
  rw [actualComplexPointSingularCohomologyULiftIso.eq_def,
    singularCochainULiftIso.eq_def] <;> exact Eq.refl _

end HodgeAtoms
