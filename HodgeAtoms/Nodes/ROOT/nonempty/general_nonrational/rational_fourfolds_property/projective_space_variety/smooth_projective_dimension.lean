module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.native_proj_geometry_facts
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety

universe u

@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension"]
theorem smooth_projective_dimension (k : Type u) [Field k] (n : ℕ) :
    Smooth
      (Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) k) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) k).toCommRingCatIso.op).symm.hom) ∧
      IsProjective
        (Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) k) ≫
          (Scheme.Spec.mapIso
            (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) k).toCommRingCatIso.op).symm.hom) ∧
      topologicalKrullDim (Proj (homogeneousSubmodule (Fin (n + 1)) k)) = n := by
  exact ⟨native_proj_smooth k n, native_proj_projective k n, native_proj_dimension k n⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety
