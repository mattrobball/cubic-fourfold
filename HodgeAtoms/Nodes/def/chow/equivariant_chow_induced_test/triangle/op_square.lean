module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Opposites

public section
open CategoryTheory Functor
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
variable {A B C D X Y Z W S : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* X] [Category* Y] [Category* Z] [Category* W] [Category* S]
/-- The two lifting criteria for a categorical pullback pass to opposite
categories, with the comparison reversed. -/
theorem labelledPrecomp_op (k : A ⥤ B) (p : A ⥤ C) (f : B ⥤ D) (g : C ⥤ D)
    (i : k ⋙ f ≅ p ⋙ g)
    (H : ∀ {x y} (n : k.obj x ⟶ k.obj y) (m : p.obj x ⟶ p.obj y),
      f.map n ≫ i.hom.app y = i.hom.app x ≫ g.map m →
      ∃! h : x ⟶ y, k.map h = n ∧ p.map h = m)
    (E : ∀ (y : B) (z : C) (e : f.obj y ≅ g.obj z),
      ∃ (x : A) (l : y ≅ k.obj x) (t : z ≅ p.obj x),
        f.map l.hom ≫ i.hom.app x = e.hom ≫ g.map t.hom) :
    let j : k.op ⋙ f.op ≅ p.op ⋙ g.op := NatIso.op i.symm
    (∀ {x y} (n : k.op.obj x ⟶ k.op.obj y) (m : p.op.obj x ⟶ p.op.obj y),
      f.op.map n ≫ j.hom.app y = j.hom.app x ≫ g.op.map m →
      ∃! h : x ⟶ y, k.op.map h = n ∧ p.op.map h = m) ∧
    (∀ (y : Bᵒᵖ) (z : Cᵒᵖ) (e : f.op.obj y ≅ g.op.obj z),
      ∃ (x : Aᵒᵖ) (l : y ≅ k.op.obj x) (t : z ≅ p.op.obj x),
        f.op.map l.hom ≫ j.hom.app x = e.hom ≫ g.op.map t.hom) := by
  intro j
  constructor
  · intro x y n m hn
    have h : i.inv.app y.unop ≫ f.map n.unop = g.map m.unop ≫ i.inv.app x.unop :=
      congrArg Quiver.Hom.unop hn
    obtain ⟨l, ⟨hl, ht⟩, hu⟩ := H (x := y.unop) (y := x.unop) n.unop m.unop (by
      apply (cancel_epi (i.inv.app y.unop)).mp
      erw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id_app,
        Category.comp_id, Iso.inv_hom_id_app_assoc])
    refine ⟨l.op, ⟨congrArg Quiver.Hom.op hl, congrArg Quiver.Hom.op ht⟩, ?_⟩
    rintro w ⟨h₁,h₂⟩
    exact congrArg Quiver.Hom.op (hu w.unop ⟨congrArg Quiver.Hom.unop h₁,
      congrArg Quiver.Hom.unop h₂⟩)
  · intro y z e
    obtain ⟨x,l,t,h⟩ := E y.unop z.unop e.unop.symm
    have he : f.mapIso l ≪≫ i.app x = e.unop.symm ≪≫ g.mapIso t := Iso.ext h
    refine ⟨Opposite.op x, l.symm.op, t.symm.op, ?_⟩
    exact congrArg Quiver.Hom.op (congrArg Iso.inv he)
end HodgeAtoms.Stack
