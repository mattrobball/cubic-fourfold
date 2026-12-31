module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The common natural identification cancels when pasting two
comparison cells at an object of a categorical pullback. -/
theorem categoricalPullback_reindex_paste
    {A A' B B' D : Type*} [Category A] [Category A'] [Category B] [Category B'] [Category D]
    (p : A ⥤ B) (q : A' ⥤ B') (f : A ⥤ A') (g : B ⥤ B')
    (e : f ⋙ q ≅ p ⋙ g) (j : D ⥤ B) (k : D ⥤ B') (J : j ⋙ g ≅ k)
    {m x : A} {m' x' : A'} {y : B} {z y' : B'} {a a' c : D}
    (l : m' ≅ f.obj m) (u : m ≅ x) (v : f.obj x ≅ x')
    (r : p.obj x ≅ j.obj a) (s : q.obj x' ≅ k.obj a')
    (t : y ≅ j.obj c) (w : y' ≅ k.obj c)
    (d : z ≅ g.obj y) (h : z ≅ y') (δ : a' ≅ a) (α : a ≅ c)
    (he : e.hom.app x = q.map v.hom ≫ s.hom ≫ k.map δ.hom ≫ J.inv.app a ≫ g.map r.inv)
    (hd : d.hom = h.hom ≫ w.hom ≫ J.inv.app c ≫ g.map t.inv) :
    ((q.mapIso l ≪≫ e.app m) ≪≫
        g.mapIso (p.mapIso u ≪≫ r ≪≫ j.mapIso α ≪≫ t.symm) ≪≫ d.symm).hom ≫ h.hom =
      (q.mapIso (l ≪≫ f.mapIso u ≪≫ v) ≪≫ s ≪≫ k.mapIso (δ ≪≫ α) ≪≫ w.symm).hom := by
  have hh : d.inv ≫ h.hom = g.map t.hom ≫ J.hom.app c ≫ w.inv := by
    rw [Iso.inv_comp_eq, hd]
    simp only [Category.assoc, ← g.map_comp_assoc, t.inv_hom_id, g.map_id, Category.id_comp,
      J.inv_hom_id_app_assoc, w.hom_inv_id, Category.comp_id]
  have hn : e.hom.app m ≫ g.map (p.map u.hom) = q.map (f.map u.hom) ≫ e.hom.app x :=
    (e.hom.naturality u.hom).symm
  have hj : J.inv.app a ≫ g.map (j.map α.hom) = k.map α.hom ≫ J.inv.app c :=
    (J.inv.naturality α.hom).symm
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hh, ← Category.assoc (e.hom.app m), hn, he]
  simp only [Category.assoc, ← g.map_comp_assoc r.inv r.hom, ← g.map_comp_assoc t.inv t.hom, r.inv_hom_id, t.inv_hom_id,
    g.map_id, Category.id_comp]
  rw [← Category.assoc (J.inv.app a), hj]
  simp only [Category.assoc, J.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
