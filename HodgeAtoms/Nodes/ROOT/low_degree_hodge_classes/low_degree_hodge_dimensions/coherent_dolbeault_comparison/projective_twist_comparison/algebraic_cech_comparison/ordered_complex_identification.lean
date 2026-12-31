module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.orderedCechUnitDegreeFamily

@[expose] public section

noncomputable section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The algebraic member of the unit-degree family is the ordered Čech complex of the projective twisting sheaf on the standard cover. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.algebraic_cech_comparison.ordered_complex_identification"]
theorem ordered_complex_identification (k : ℤ) :
    let gradedC := fun n => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n
    let P : Scheme.{0} := Proj gradedC
    let L : P.Modules := Proj.twistingSheaf gradedC k
    let F_sh := (SheafOfModules.toSheaf P.ringCatSheaf).obj L
    let U : Fin 6 → Opens P.toTopCat := fun i => Proj.basicOpen gradedC (MvPolynomial.X i)
    (strictMonoCechComplexFunctor U).obj F_sh.obj = (orderedCechUnitDegreeFamily k).source := by
  rfl

end HodgeAtoms
end
