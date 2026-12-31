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

/-- Transfer a square from the four charts to the restricted composites.
All comparisons are vertical, and the resulting cell satisfies the
component equality used to transport the pullback property. -/
theorem markedChart_paste_cell
    (k : A ⥤ B) (p : A ⥤ C) (f : B ⥤ D) (g : C ⥤ D)
    (a : X ⥤ Y) (b : X ⥤ Z) (c : Y ⥤ W) (d : Z ⥤ W)
    (I : A ⥤ X) (J : B ⥤ Y) (L : C ⥤ Z) (M : D ⥤ W)
    (i : k ⋙ f ≅ p ⋙ g) (u : k ⋙ J ≅ I ⋙ a) (v : p ⋙ L ≅ I ⋙ b)
    (r : f ⋙ M ≅ J ⋙ c) (s : g ⋙ M ≅ L ⋙ d)
    (q : W ⥤ S)
    (hi : ∀ x, ∃ h, (M ⋙ q).map (i.hom.app x) = eqToHom h)
    (hu : ∀ x, ∃ h, (c ⋙ q).map (u.hom.app x) = eqToHom h)
    (hv : ∀ x, ∃ h, (d ⋙ q).map (v.hom.app x) = eqToHom h)
    (hr : ∀ y, ∃ h, q.map (r.hom.app y) = eqToHom h)
    (hs : ∀ z, ∃ h, q.map (s.hom.app z) = eqToHom h) :
    ∃ j : I ⋙ a ⋙ c ≅ I ⋙ b ⋙ d,
      (∀ x, ∃ h, q.map (j.hom.app x) = eqToHom h) ∧
      ∀ x, r.hom.app (k.obj x) ≫ c.map (u.hom.app x) ≫ j.hom.app x =
        M.map (i.hom.app x) ≫ s.hom.app (p.obj x) ≫ d.map (v.hom.app x) := by
  let j : I ⋙ a ⋙ c ≅ I ⋙ b ⋙ d :=
    isoWhiskerRight u.symm c ≪≫ isoWhiskerLeft k r.symm ≪≫ isoWhiskerRight i M ≪≫
    isoWhiskerLeft p s ≪≫ isoWhiskerRight v d
  have hc (x) : r.hom.app (k.obj x) ≫ c.map (u.hom.app x) ≫ j.hom.app x =
        M.map (i.hom.app x) ≫ s.hom.app (p.obj x) ≫ d.map (v.hom.app x) := by
    change _ ≫ _ ≫ c.map (u.inv.app x) ≫ r.inv.app (k.obj x) ≫ _ = _
    erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id,
      Category.id_comp, Iso.hom_inv_id_app_assoc]
    rfl
  refine ⟨j, ?_, hc⟩
  intro x
  obtain ⟨ei, hi⟩ := hi x
  obtain ⟨eu, hu⟩ := hu x
  obtain ⟨ev, hv⟩ := hv x
  obtain ⟨er, hr⟩ := hr (k.obj x)
  obtain ⟨es, hs⟩ := hs (p.obj x)
  have e := congrArg q.map (hc x)
  simp only [Functor.map_comp] at e
  simp only [Functor.comp_map] at hi hu hv
  rw [hr, hu, hi, hs, hv, eqToHom_trans_assoc, eqToHom_trans, eqToHom_trans] at e
  refine ⟨(er.trans eu).symm.trans (ei.trans (es.trans ev)), ?_⟩
  apply (cancel_epi (eqToHom (er.trans eu))).mp
  rw [e, eqToHom_trans]
end HodgeAtoms.Stack
