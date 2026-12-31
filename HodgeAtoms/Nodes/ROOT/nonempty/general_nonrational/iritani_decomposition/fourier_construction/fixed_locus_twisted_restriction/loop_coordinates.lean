module
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso
public section
open CategoryTheory
namespace HodgeAtoms

/-- Pointwise compatibility of the two projections for a translated
family. The inverse loop is absorbed by the base comparison. -/
theorem bigJFixed_loop_coordinates {T M B C : Type*}
    [Category* T] [Category* M] [Category* B] [Category* C]
    (g : M ⥤ B) (q : C ⥤ B) (a b : T ⥤ M) (u : b ⋙ g ≅ a ⋙ g)
    {x y : T} (ζ : x ⟶ y) {w v z z' t : M} {s s' p p' r : C} {d : B}
    (α : w ⟶ a.obj x) (β : v ≅ b.obj x) (ep : b.obj y ⟶ t) (ea : a.obj y ⟶ t)
    (c : g.obj t ⟶ d) (η : d ⟶ d)
    (hc : g.map ea ≫ c ≫ η = u.inv.app y ≫ g.map ep ≫ c)
    (K : g.obj w ⟶ q.obj s) (L : g.obj v ⟶ q.obj s') (δ : s ⟶ s')
    (ht : g.map α ≫ u.inv.app x ≫ g.map β.inv ≫ L = K ≫ q.map δ)
    (O : z ⟶ t) (O' : z' ⟶ t) (R : p ⟶ r) (R' : p' ≅ r)
    (S : g.obj z ⟶ q.obj p) (S' : g.obj z' ⟶ q.obj p') (F : d ⟶ q.obj r)
    (h : S ≫ q.map R = g.map O ≫ c ≫ F)
    (h' : S' ≫ q.map R'.hom = g.map O' ≫ c ≫ η ≫ F)
    (e : v ⟶ z) (e' : s' ⟶ p) (E : w ⟶ z')
    (he : g.map e ≫ S = L ≫ q.map e')
    (hp : e ≫ O = β.hom ≫ b.map ζ ≫ ep)
    (ha : E ≫ O' = α ≫ a.map ζ ≫ ea) :
    g.map E ≫ S' = K ≫ q.map (δ ≫ e' ≫ R ≫ R'.inv) := by
  have hu := u.inv.naturality ζ
  change g.map (a.map ζ) ≫ u.inv.app y = u.inv.app x ≫ g.map (b.map ζ) at hu
  apply (cancel_mono (q.map R'.hom)).mp
  rw [Category.assoc, h', ← g.map_comp_assoc, ha, g.map_comp, g.map_comp,
    Category.assoc, Category.assoc, ← Category.assoc c, ← Category.assoc (g.map ea),
    hc, Category.assoc, Category.assoc, ← Category.assoc (g.map (a.map ζ)), hu,
    Category.assoc, Category.assoc K, ← q.map_comp, Category.assoc δ, Category.assoc e',
    Category.assoc R, R'.inv_hom_id, Category.comp_id, q.map_comp, ← Category.assoc K,
    ← ht, Category.assoc, Category.assoc, Category.assoc, q.map_comp, ← Category.assoc L,
    ← he, Category.assoc, h, ← g.map_comp_assoc e, hp, g.map_comp, g.map_comp,
    Category.assoc, ← g.map_comp_assoc β.inv, β.inv_hom_id, g.map_id, Category.id_comp, Category.assoc]
end HodgeAtoms
