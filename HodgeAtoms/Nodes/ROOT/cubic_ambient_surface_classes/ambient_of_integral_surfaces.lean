module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_class_ambient
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.rational_chow_range
public import HodgeAtoms.Nodes.ROOT.cubic_fiber_ambient_surface_classes

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

/-- If every integral surface of a cubic fiber has ambient class, the whole rational cycle-class
image lies in the line spanned by the hyperplane square. -/
@[blueprint "cubic_ambient_of_integral_surfaces"]
theorem cubicAmbientOfIntegralSurfaces
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (hD : ∀ D, cubicSurfaceClassAmbient b D) :
    cubicFiberHasOnlyAmbientSurfaceClasses b := by
  intro i1 i2 i3 i4 i5 i6 ι i7 hι T h
  have hq : QuasiCompact (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left) :=
    inferInstanceAs (QuasiCompact
      (Over.mk (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)).hom)
  have hc : CompactSpace ↥(Over.mk
      (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)).left := by
    have : CompactSpace ↥(Spec (CommRingCat.of ℂ)) := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (Y := Spec (CommRingCat.of ℂ))
      (pullback.snd «def.parameter_space_of_cubics».2.2.2 b.left)
  refine @rationalChowRangeLeOfIntegral _ i2 hc 2 _ _ _ _ _ ?_
  intro D
  have hx := @hD D i1 i2 i3 i4 i5 i6 ι i7 hι
  dsimp only at hx
  with_reducible exact hx

end HodgeAtoms
