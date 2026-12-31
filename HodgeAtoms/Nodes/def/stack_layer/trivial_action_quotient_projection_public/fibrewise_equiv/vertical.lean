module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section

open CategoryTheory

namespace HodgeAtoms.Stack

theorem vertical_square_composite {C : Type*} [Category* C] {B : Type*} [Category* B]
    (π : C ⥤ B) [π.Faithful] {a b c d e f : C}
    (m : a ⟶ f) (i : a ⟶ b) (j : b ⟶ c) (k : c ⟶ d) (l : d ⟶ e) (r : f ≅ e)
    (hm : ∃ h, π.map m = eqToHom h)
    (hi : ∃ h, π.map i = eqToHom h)
    (hj : ∃ h, π.map j = eqToHom h)
    (hk : ∃ h, π.map k = eqToHom h)
    (hl : ∃ h, π.map l = eqToHom h)
    (hr : ∃ h, π.map r.hom = eqToHom h) :
    m = i ≫ j ≫ k ≫ l ≫ r.inv := by
  obtain ⟨_, hm⟩ := hm
  obtain ⟨_, hi⟩ := hi
  obtain ⟨_, hj⟩ := hj
  obtain ⟨_, hk⟩ := hk
  obtain ⟨_, hl⟩ := hl
  obtain ⟨_, hr⟩ := hr
  apply (cancel_mono r.hom).1
  simp only [Category.assoc, r.inv_hom_id, Category.comp_id]
  apply π.map_injective
  simp only [Functor.map_comp, hm, hi, hj, hk, hl, hr, eqToHom_trans]

end HodgeAtoms.Stack
