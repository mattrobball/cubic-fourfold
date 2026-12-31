module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- The pasted isomorphisms intertwine a change of chart with the map
between the second projections of the lifts. -/
theorem chart_point_of_lift_change
    {P Z S B : Type*} [Category* P] [Category* Z] [Category* S] [Category* B]
    (z : Z ⥤ B) (e : S ⥤ B) (q : P ⥤ Z)
    (L : P ⥤ CategoricalPullback z e) (θ : q ≅ L ⋙ CategoricalPullback.π₁ z e)
    {p p' : P} {v v' : Z} (a : q.obj p ≅ v) (a' : q.obj p' ≅ v')
    (f : p ⟶ p') (b : v ⟶ v') (h : q.map f ≫ a'.hom = a.hom ≫ b) :
    e.map (L.map f).snd ≫
        (z.mapIso (a'.symm ≪≫ θ.app p') ≪≫ (L.obj p').iso).symm.hom =
      (z.mapIso (a.symm ≪≫ θ.app p) ≪≫ (L.obj p).iso).symm.hom ≫ z.map b := by
  have ht : (L.map f).fst ≫ θ.inv.app p' = θ.inv.app p ≫ q.map f :=
    θ.inv.naturality f
  have hc : (L.map f).fst ≫ θ.inv.app p' ≫ a'.hom =
      (θ.inv.app p ≫ a.hom) ≫ b := by
    erw [← Category.assoc, ht, Category.assoc, h, Category.assoc]
    rfl
  change e.map (L.map f).snd ≫ (L.obj p').iso.inv ≫ z.map (θ.inv.app p' ≫ a'.hom) =
    ((L.obj p).iso.inv ≫ z.map (θ.inv.app p ≫ a.hom)) ≫ z.map b
  erw [← Category.assoc, (L.map f).w', Category.assoc, ← z.map_comp, hc,
    z.map_comp (θ.inv.app p ≫ a.hom) b, Category.assoc]
  rfl

end HodgeAtoms.Stack
