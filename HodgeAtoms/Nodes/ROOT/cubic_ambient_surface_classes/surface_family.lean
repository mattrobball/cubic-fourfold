module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A flat family of integral surfaces in the universal smooth cubic, over an integral smooth
finite-type complex base `T` mapping to the parameter space. -/
@[blueprint "cubic_surface_family"]
structure CubicSurfaceFamily where
  /-- The parameter scheme of the family. -/
  T : Scheme.{0}
  /-- The map from the parameter scheme to the smooth-cubic parameter space. -/
  toB : T ⟶ «def.parameter_space_of_cubics».2.1.toScheme
  /-- The total space of the family of surfaces. -/
  W : Scheme.{0}
  /-- The embedding of the total space in the pulled-back universal cubic. -/
  i : W ⟶ pullback toB «def.parameter_space_of_cubics».2.2.2
  isIntegral_T : IsIntegral T
  smooth_T : Smooth (toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
    «def.parameter_space_of_cubics».1.hom)
  quasiCompact_T : QuasiCompact (toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
    «def.parameter_space_of_cubics».1.hom)
  isClosedImmersion_i : IsClosedImmersion i
  flat : Flat (i ≫ pullback.fst toB «def.parameter_space_of_cubics».2.2.2)
  /-- Every complex fiber of the family is an integral surface. -/
  fiber_integral : ∀ t : Spec (CommRingCat.of ℂ) ⟶ T,
    t ≫ toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom = 𝟙 _ →
      IsIntegral (pullback (C := Scheme.{0})
          (i ≫ pullback.fst toB «def.parameter_space_of_cubics».2.2.2) t) ∧
        topologicalKrullDim ↥(pullback (C := Scheme.{0})
          (i ≫ pullback.fst toB «def.parameter_space_of_cubics».2.2.2) t) = 2

end HodgeAtoms
