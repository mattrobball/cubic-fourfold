module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Unfolding equation for `spaceRestrictionMap` on sections: the underlying section is the
image under `f`. -/
theorem spaceRestrictionMap_app {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    (f : F ⟶ F') (hf : f ≫ q' = q) (X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ)
    (x : (spaceRestriction B S hS F q).toFunctor.obj X) :
    ((spaceRestrictionMap f hf).app X x).1 = f.app _ x.1 := by
  rfl

/-- Composing `spaceRestrictionMap` with the subfunctor inclusion recovers the inclusion
composed with the whiskering of `f`. -/
theorem spaceRestrictionMap_comp_ι {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    (f : F ⟶ F') (hf : f ≫ q' = q) :
    spaceRestrictionMap f hf ≫ (spaceRestriction B S hS F' q').ι =
      (spaceRestriction B S hS F q).ι ≫ Functor.whiskerLeft (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op f := by
  exact Subfunctor.lift_ι _ _

/-- Restriction to a big fppf site respects composition of morphisms of presheaves over `S`. -/
theorem spaceRestrictionMap_comp {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' F'' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    {q'' : F'' ⟶ yoneda.obj S} (f : F ⟶ F') (g : F' ⟶ F'') (hf : f ≫ q' = q)
    (hg : g ≫ q'' = q') (hfg : (f ≫ g) ≫ q'' = q) :
    spaceRestrictionMap (B := B) (hS := hS) f hf ≫ spaceRestrictionMap g hg =
      spaceRestrictionMap (f ≫ g) hfg := by
  ext X x
  rfl

/-- Restriction to a big fppf site sends the identity morphism to the identity morphism. -/
theorem spaceRestrictionMap_id {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} (hq : (𝟙 F) ≫ q = q) :
    spaceRestrictionMap (B := B) (hS := hS) (𝟙 F) hq =
      𝟙 (spaceRestriction B S hS F q).toFunctor := by
  ext X x
  rfl

end HodgeAtoms.Stack.StacksBridge
