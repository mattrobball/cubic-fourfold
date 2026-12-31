module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

/-- A function between the hom-sets of two categorical pullbacks whose components are
heterogeneously equal to the projections of the source, where the target objects are the
"twists" `⟨x.fst, x.snd, x.iso ≪≫ e.app x.snd⟩`, is bijective. -/
theorem bijective_of_heq_projections
    {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ B} {G : C ⥤ B}
    {x y : CategoricalPullback F G} (e : G ≅ G)
    {x' y' : CategoricalPullback F G}
    (hx' : x' = ⟨x.fst, x.snd, x.iso ≪≫ e.app x.snd⟩)
    (hy' : y' = ⟨y.fst, y.snd, y.iso ≪≫ e.app y.snd⟩)
    (m : (x ⟶ y) → (x' ⟶ y'))
    (hm : ∀ f : x ⟶ y, HEq (m f).fst f.fst ∧ HEq (m f).snd f.snd) :
    Function.Bijective m := by
  subst hx'
  subst hy'
  constructor
  · intro f g hfg
    have hfst : (m f).fst = f.fst := eq_of_heq (hm f).1
    have hgst : (m g).fst = g.fst := eq_of_heq (hm g).1
    have hsnd : (m f).snd = f.snd := eq_of_heq (hm f).2
    have hgsd : (m g).snd = g.snd := eq_of_heq (hm g).2
    have hff : (m f).fst = (m g).fst := congrArg CategoricalPullback.Hom.fst hfg
    have hss : (m f).snd = (m g).snd := congrArg CategoricalPullback.Hom.snd hfg
    exact CategoricalPullback.hom_ext (hfst.symm.trans (hff.trans hgst))
      (hsnd.symm.trans (hss.trans hgsd))
  · intro k
    have hkw := k.w
    have hnat := e.hom.naturality k.snd
    have h1 : (F.map k.fst ≫ y.iso.hom) ≫ (e.hom).app y.snd
        = (x.iso.hom ≫ G.map k.snd) ≫ (e.hom).app y.snd := by
      calc (F.map k.fst ≫ y.iso.hom) ≫ (e.hom).app y.snd
          = F.map k.fst ≫ (y.iso.hom ≫ (e.hom).app y.snd) := by rw [Category.assoc]
        _ = (x.iso.hom ≫ (e.hom).app x.snd) ≫ G.map k.snd := hkw
        _ = x.iso.hom ≫ ((e.hom).app x.snd ≫ G.map k.snd) := by rw [Category.assoc]
        _ = x.iso.hom ≫ (G.map k.snd ≫ (e.hom).app y.snd) := by rw [← hnat]
        _ = (x.iso.hom ≫ G.map k.snd) ≫ (e.hom).app y.snd := by rw [← Category.assoc]
    have hw : F.map k.fst ≫ y.iso.hom = x.iso.hom ≫ G.map k.snd :=
      (Iso.cancel_iso_hom_right _ _ (e.app y.snd)).mp h1
    refine ⟨⟨k.fst, k.snd, hw⟩, ?_⟩
    exact CategoricalPullback.hom_ext (eq_of_heq (hm _).1) (eq_of_heq (hm _).2)

/-- The map on homs of a functor of a categorical pullback into itself, whose objects are the
"twists" `⟨x.fst, x.snd, x.iso ≪≫ e.app x.snd⟩` and whose action on morphisms is heterogeneously
equal to the projections on each component, is bijective. This is the pointwise bijectivity of
the hom-map needed to apply `HodgeAtoms.isEquivalence_of_nilpotent_orbit` to a rescaling functor. -/
theorem twoFiberProduct_lift_map_bijective
    {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ B} {G : C ⥤ B}
    (L : CategoricalPullback F G ⥤ CategoricalPullback F G)
    (x y : CategoricalPullback F G) (e : G ≅ G)
    (hx : L.obj x = ⟨x.fst, x.snd, x.iso ≪≫ e.app x.snd⟩)
    (hy : L.obj y = ⟨y.fst, y.snd, y.iso ≪≫ e.app y.snd⟩)
    (hproj : ∀ f : x ⟶ y, HEq (L.map f).fst f.fst ∧ HEq (L.map f).snd f.snd) :
    Function.Bijective (L.map (X := x) (Y := y)) :=
  bijective_of_heq_projections e hx hy _ hproj

end HodgeAtoms.Stack
