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
variable (k : A ⥤ B) (p : A ⥤ C) (f : B ⥤ D) (g : C ⥤ D)
    (a : X ⥤ Y) (b : X ⥤ Z) (c : Y ⥤ W) (d : Z ⥤ W)
    (I : A ⥤ X) (J : B ⥤ Y) (L : C ⥤ Z) (M : D ⥤ W)
    (i : k ⋙ f ≅ p ⋙ g) (u : k ⋙ J ≅ I ⋙ a) (v : p ⋙ L ≅ I ⋙ b)
    (r : f ⋙ M ≅ J ⋙ c) (s : g ⋙ M ≅ L ⋙ d)
    (j : a ⋙ c ≅ b ⋙ d)
    (hc : ∀ x, r.hom.app (k.obj x) ≫ c.map (u.hom.app x) ≫ j.hom.app (I.obj x) =
        M.map (i.hom.app x) ≫ s.hom.app (p.obj x) ≫ d.map (v.hom.app x))
include hc

/-- Transfer the unique lifting property on arrows through a comparison of
fully faithful charts, for any two objects in the chart image. -/
theorem markedChart_transfer_hom [I.Full] [I.Faithful] [J.Full] [J.Faithful]
    [L.Full] [L.Faithful] [M.Faithful]
    (H : ∀ {x y} (n : k.obj x ⟶ k.obj y) (m : p.obj x ⟶ p.obj y),
      f.map n ≫ i.hom.app y = i.hom.app x ≫ g.map m →
      ∃! h : x ⟶ y, k.map h = n ∧ p.map h = m)
    {x y : A} (n : a.obj (I.obj x) ⟶ a.obj (I.obj y))
    (m : b.obj (I.obj x) ⟶ b.obj (I.obj y))
    (hn : c.map n ≫ j.hom.app (I.obj y) = j.hom.app (I.obj x) ≫ d.map m) :
    ∃! h : I.obj x ⟶ I.obj y, a.map h = n ∧ b.map h = m := by
  let N : k.obj x ⟶ k.obj y := J.preimage (u.hom.app x ≫ n ≫ u.inv.app y)
  let T : p.obj x ⟶ p.obj y := L.preimage (v.hom.app x ≫ m ≫ v.inv.app y)
  have eN : J.map N ≫ u.hom.app y = u.hom.app x ≫ n := by
    simp [N]
  have eT : L.map T ≫ v.hom.app y = v.hom.app x ≫ m := by
    simp [T]
  have er : M.map (f.map N) ≫ r.hom.app (k.obj y) = r.hom.app (k.obj x) ≫ c.map (J.map N) :=
    r.hom.naturality N
  have es : M.map (g.map T) ≫ s.hom.app (p.obj y) = s.hom.app (p.obj x) ≫ d.map (L.map T) :=
    s.hom.naturality T
  have eq : f.map N ≫ i.hom.app y = i.hom.app x ≫ g.map T := by
    apply M.map_injective
    apply (cancel_mono (s.hom.app (p.obj y) ≫ d.map (v.hom.app y))).mp
    simp only [Functor.map_comp, Category.assoc]
    erw [← hc y, ← Category.assoc, er, Category.assoc, ← Functor.map_comp_assoc,
      eN, Functor.map_comp, Category.assoc, hn, ← Category.assoc (M.map (g.map T)), es]
    simp only [Category.assoc]
    erw [← d.map_comp, eT, d.map_comp, ← Category.assoc (c.map (u.hom.app x)),
      ← Category.assoc, hc x]
    simp only [Category.assoc]
  have iff (h : x ⟶ y) : (k.map h = N ∧ p.map h = T) ↔
      (a.map (I.map h) = n ∧ b.map (I.map h) = m) := by
    have eu : J.map (k.map h) ≫ u.hom.app y = u.hom.app x ≫ a.map (I.map h) := u.hom.naturality h
    have ev : L.map (p.map h) ≫ v.hom.app y = v.hom.app x ≫ b.map (I.map h) := v.hom.naturality h
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [h₁, eN] at eu
      rw [h₂, eT] at ev
      exact ⟨(cancel_epi _).mp eu.symm, (cancel_epi _).mp ev.symm⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁] at eu
      rw [h₂] at ev
      exact ⟨J.map_injective ((cancel_mono _).mp (eu.trans eN.symm)),
        L.map_injective ((cancel_mono _).mp (ev.trans eT.symm))⟩
  obtain ⟨h, hh, hu⟩ := H N T eq
  refine ⟨I.map h, (iff h).mp hh, fun l hl => ?_⟩
  have e := hu (I.preimage l) ((iff _).mpr (by rw [I.map_preimage]; exact hl))
  rw [← e, I.map_preimage]

/-- A compatible pair in the two chart images lifts through the ambient
square when compatible pairs lift on the charts. -/
theorem markedChart_transfer_obj [M.Full] [M.Faithful]
    (H : ∀ (y : B) (z : C) (e : f.obj y ≅ g.obj z),
      ∃ (x : A) (l : y ≅ k.obj x) (t : z ≅ p.obj x),
        f.map l.hom ≫ i.hom.app x = e.hom ≫ g.map t.hom)
    (y : B) (z : C) (e : c.obj (J.obj y) ≅ d.obj (L.obj z)) :
    ∃ (x : X) (l : J.obj y ≅ a.obj x) (t : L.obj z ≅ b.obj x),
        c.map l.hom ≫ j.hom.app x = e.hom ≫ d.map t.hom := by
  let E : f.obj y ≅ g.obj z := M.preimageIso (r.app y ≪≫ e ≪≫ (s.app z).symm)
  have he : M.map E.hom ≫ s.hom.app z = r.hom.app y ≫ e.hom := by
    simp [E, Functor.preimageIso]
  obtain ⟨x, l, t, h⟩ := H y z E
  have er : M.map (f.map l.hom) ≫ r.hom.app (k.obj x) =
      r.hom.app y ≫ c.map (J.map l.hom) := r.hom.naturality l.hom
  have es : M.map (g.map t.hom) ≫ s.hom.app (p.obj x) =
      s.hom.app z ≫ d.map (L.map t.hom) := s.hom.naturality t.hom
  refine ⟨I.obj x, J.mapIso l ≪≫ u.app x, L.mapIso t ≪≫ v.app x, ?_⟩
  apply (cancel_epi (r.hom.app y)).mp
  change _ ≫ c.map (J.map l.hom ≫ u.hom.app x) ≫ _ = _ ≫ e.hom ≫ d.map (L.map t.hom ≫ v.hom.app x)
  erw [c.map_comp, d.map_comp, Category.assoc, ← Category.assoc, ← er, Category.assoc, hc,
    ← Category.assoc, ← M.map_comp, h, M.map_comp, Category.assoc,
    ← Category.assoc (M.map (g.map t.hom)), es, Category.assoc, ← Category.assoc (M.map E.hom), he]
  simp only [Category.assoc]
end HodgeAtoms.Stack
