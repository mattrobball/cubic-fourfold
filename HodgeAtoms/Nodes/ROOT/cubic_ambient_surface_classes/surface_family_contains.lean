module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicGeometry.Chow.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- The integral surface with generic point `D` in the fiber over `b` is the underlying set of
the fiber of the family at some complex point `t` of its parameter scheme lying over `b`. -/
@[blueprint "cubic_surface_family_contains"]
def CubicSurfaceFamily.Contains (F : CubicSurfaceFamily)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2) : Prop :=
  ∃ t : Spec (CommRingCat.of ℂ) ⟶ F.T, t ≫ F.toB = b.left ∧
    (pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left) ⁻¹'
        Set.range (pullback.fst (C := Scheme.{0})
            (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫
          F.i ≫ pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2) =
      closure {D.1}

end HodgeAtoms
