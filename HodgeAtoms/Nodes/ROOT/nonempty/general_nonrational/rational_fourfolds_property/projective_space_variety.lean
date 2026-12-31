module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety

@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety"]
theorem properties :
    let A := homogeneousSubmodule (Fin 5) ℂ
    let X := Proj A
    let f := Proj.toSpecZero A ≫
      (Scheme.Spec.mapIso (ProjectiveSpace.degreeZeroEquiv (Fin 5) ℂ).toCommRingCatIso.op).symm.hom
    AlgebraicGeometry.IsIntegral X ∧ ConnectedSpace X ∧ Smooth f ∧ IsProjective f ∧ IsSeparated f ∧
      IsProper f ∧ QuasiCompact f ∧ LocallyOfFiniteType f ∧ topologicalKrullDim X = 4 := by
  dsimp only
  have hi := integral_connected ℂ 4
  have hs := smooth_projective_dimension ℂ 4
  have : IsProjective
      (Proj.toSpecZero (homogeneousSubmodule (Fin 5) ℂ) ≫
        (Scheme.Spec.mapIso (ProjectiveSpace.degreeZeroEquiv (Fin 5) ℂ).toCommRingCatIso.op).symm.hom) := hs.2.1
  refine ⟨hi.1, hi.2, hs.1, hs.2.1, inferInstance, inferInstance, inferInstance, inferInstance,
    hs.2.2⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety
