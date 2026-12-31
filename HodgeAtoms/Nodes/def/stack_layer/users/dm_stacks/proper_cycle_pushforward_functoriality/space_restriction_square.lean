module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api

/-!
# Transport of a presheaf square to a big fppf site

Given a commutative square of scheme presheaves over a base scheme `S`, restricting
every corner to the big fppf site of `S` and then identifying the two right-hand
corners with `X'` and `Y'` gives a commutative square whose left and right sides are
the restrictions of the two maps into those corners followed by the identifications,
whose top is the restriction of the top map, and whose bottom is the given map
`X' -> Y'`. This is the generic restriction step used, with the maps named as in
`isCoarseImageWeight_iff`, before applying `degreeOverImage_square` in
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transport of a presheaf square to a big fppf site: see the file docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one.space_restriction_square"]
theorem spaceRestrictionSquare {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F G FX FY : SchemePresheaf.{u}}
    {qFX : FX ⟶ yoneda.obj S} {qFY : FY ⟶ yoneda.obj S}
    {t : F ⟶ G} {jX : F ⟶ FX} {jY : G ⟶ FY} {fM : FX ⟶ FY}
    (hsqM : t ≫ jY = jX ≫ fM)
    (hfMbase : fM ≫ qFY = qFX)
    {X' Y' : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X' ⟶ Y'}
    {αX : (StacksBridge.spaceRestriction B S hS FX qFX).toFunctor ≅ X'}
    {αY : (StacksBridge.spaceRestriction B S hS FY qFY).toFunctor ≅ Y'}
    (hαf : αX.hom ≫ f = StacksBridge.spaceRestrictionMap fM hfMbase ≫ αY.hom) :
    ∃ ht : t ≫ (jY ≫ qFY) = jX ≫ qFX,
      StacksBridge.spaceRestrictionMap t ht ≫
          (StacksBridge.spaceRestrictionMap (q := jY ≫ qFY) (q' := qFY) jY rfl ≫ αY.hom) =
        (StacksBridge.spaceRestrictionMap (q := jX ≫ qFX) (q' := qFX) jX rfl ≫ αX.hom) ≫ f := by
  have ht : t ≫ (jY ≫ qFY) = jX ≫ qFX := by
    calc t ≫ (jY ≫ qFY) = (t ≫ jY) ≫ qFY := (Category.assoc t jY qFY).symm
      _ = (jX ≫ fM) ≫ qFY := by rw [hsqM]
      _ = jX ≫ (fM ≫ qFY) := Category.assoc jX fM qFY
      _ = jX ≫ qFX := by rw [hfMbase]
  have htY : (t ≫ jY) ≫ qFY = jX ≫ qFX := (Category.assoc t jY qFY).trans ht
  have htX : (jX ≫ fM) ≫ qFY = jX ≫ qFX := by rw [Category.assoc, hfMbase]
  have hmidι : StacksBridge.spaceRestrictionMap (t ≫ jY) htY ≫
        (StacksBridge.spaceRestriction B S hS FY qFY).ι =
      StacksBridge.spaceRestrictionMap (jX ≫ fM) htX ≫
        (StacksBridge.spaceRestriction B S hS FY qFY).ι := by
    rw [StacksBridge.spaceRestrictionMap_comp_ι, StacksBridge.spaceRestrictionMap_comp_ι, hsqM]
  have hmid : StacksBridge.spaceRestrictionMap (t ≫ jY) htY =
      StacksBridge.spaceRestrictionMap (jX ≫ fM) htX :=
    (cancel_mono _).mp hmidι
  refine ⟨ht, ?_⟩
  calc StacksBridge.spaceRestrictionMap t ht ≫
          (StacksBridge.spaceRestrictionMap (q := jY ≫ qFY) (q' := qFY) jY rfl ≫ αY.hom)
      = (StacksBridge.spaceRestrictionMap t ht ≫
          StacksBridge.spaceRestrictionMap (q := jY ≫ qFY) (q' := qFY) jY rfl) ≫ αY.hom :=
        (Category.assoc _ _ _).symm
    _ = StacksBridge.spaceRestrictionMap (t ≫ jY) htY ≫ αY.hom := by
        rw [StacksBridge.spaceRestrictionMap_comp t jY ht rfl htY]
    _ = StacksBridge.spaceRestrictionMap (jX ≫ fM) htX ≫ αY.hom := by rw [hmid]
    _ = (StacksBridge.spaceRestrictionMap (q := jX ≫ qFX) (q' := qFX) jX rfl ≫
          StacksBridge.spaceRestrictionMap fM hfMbase) ≫ αY.hom := by
        rw [StacksBridge.spaceRestrictionMap_comp jX fM rfl hfMbase htX]
    _ = StacksBridge.spaceRestrictionMap (q := jX ≫ qFX) (q' := qFX) jX rfl ≫
          (StacksBridge.spaceRestrictionMap fM hfMbase ≫ αY.hom) := Category.assoc _ _ _
    _ = StacksBridge.spaceRestrictionMap (q := jX ≫ qFX) (q' := qFX) jX rfl ≫
          (αX.hom ≫ f) := by rw [← hαf]
    _ = (StacksBridge.spaceRestrictionMap (q := jX ≫ qFX) (q' := qFX) jX rfl ≫
          αX.hom) ≫ f := (Category.assoc _ _ _).symm

end HodgeAtoms.Stack
