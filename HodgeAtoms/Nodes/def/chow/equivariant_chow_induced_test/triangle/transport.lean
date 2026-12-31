module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Whiskering

public section
open CategoryTheory Functor
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
variable {A B C D X Y Z W S : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* X] [Category* Y] [Category* Z] [Category* W] [Category* S]
variable (a : X ⥤ Y) (b : X ⥤ Z) (c : Y ⥤ W) (d : Z ⥤ W) (j : a ⋙ c ≅ b ⋙ d)

/-- Transport unique lifting in a square from chart objects to isomorphic objects. -/
theorem chart_hom_iso {x y x' y' : X} (e : x ≅ x') (t : y ≅ y')
    (H : ∀ (n : a.obj x ⟶ a.obj y) (m : b.obj x ⟶ b.obj y),
      c.map n ≫ j.hom.app y = j.hom.app x ≫ d.map m →
      ∃! h : x ⟶ y, a.map h = n ∧ b.map h = m)
    (n : a.obj x' ⟶ a.obj y') (m : b.obj x' ⟶ b.obj y')
    (hn : c.map n ≫ j.hom.app y' = j.hom.app x' ≫ d.map m) :
    ∃! h : x' ⟶ y', a.map h = n ∧ b.map h = m := by
  have he : c.map (a.map e.hom) ≫ j.hom.app x' = j.hom.app x ≫ d.map (b.map e.hom) :=
    j.hom.naturality _
  have ht : c.map (a.map t.inv) ≫ j.hom.app y = j.hom.app y' ≫ d.map (b.map t.inv) :=
    j.hom.naturality _
  obtain ⟨h, ⟨ha, hb⟩, hu⟩ := H (a.map e.hom ≫ n ≫ a.map t.inv) (b.map e.hom ≫ m ≫ b.map t.inv)
    (by simp only [Functor.map_comp, Category.assoc, ht]
        rw [← Category.assoc (c.map n), hn, Category.assoc, ← Category.assoc, he, Category.assoc])
  refine ⟨e.inv ≫ h ≫ t.hom, ⟨?_, ?_⟩, fun l hl => ?_⟩
  · simp only [Functor.map_comp, ha, Category.assoc]; rw [← a.map_comp_assoc, ← a.map_comp t.inv, t.inv_hom_id, e.inv_hom_id, a.map_id, a.map_id, Category.id_comp, Category.comp_id]
  · simp only [Functor.map_comp, hb, Category.assoc]; rw [← b.map_comp_assoc, ← b.map_comp t.inv, t.inv_hom_id, e.inv_hom_id, b.map_id, b.map_id, Category.id_comp, Category.comp_id]
  · have h' := hu (e.hom ≫ l ≫ t.inv) (by simp [hl.1, hl.2])
    rw [← h']
    simp

/-- Transport compatible object lifting to the essential images of the
two charts by composing with the chosen isomorphisms. -/
theorem chart_obj_iso {y y' : Y} {z z' : Z} (l : y ≅ y') (r : z ≅ z')
    (H : ∀ e : c.obj y ≅ d.obj z, ∃ (x : X) (u : y ≅ a.obj x) (v : z ≅ b.obj x),
        c.map u.hom ≫ j.hom.app x = e.hom ≫ d.map v.hom)
    (e : c.obj y' ≅ d.obj z') :
    ∃ (x : X) (u : y' ≅ a.obj x) (v : z' ≅ b.obj x),
        c.map u.hom ≫ j.hom.app x = e.hom ≫ d.map v.hom := by
  obtain ⟨x, u, v, h⟩ := H (c.mapIso l ≪≫ e ≪≫ d.mapIso r.symm)
  refine ⟨x, l.symm ≪≫ u, r.symm ≪≫ v, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc] at h ⊢
  rw [h, ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp]
end HodgeAtoms.Stack
