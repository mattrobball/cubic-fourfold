module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family_contains
import all HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family_contains

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- A complex parameter of a family and its fiber image certify membership in the family. -/
theorem CubicSurfaceFamily.contains_of_fiber (F : CubicSurfaceFamily)
    {b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))}
    {D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2}
    (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht : t ≫ F.toB = b.left)
    (hD : (pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left) ⁻¹'
        Set.range (pullback.fst (C := Scheme.{0})
            (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫
          F.i ≫ pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2) =
      closure {D.1}) : F.Contains b D :=
  ⟨t, ht, hD⟩

end HodgeAtoms
