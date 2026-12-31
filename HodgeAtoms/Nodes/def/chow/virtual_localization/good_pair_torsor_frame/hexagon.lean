module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public section
open CategoryTheory
namespace HodgeAtoms

/-- A comparison of the reverse routes between opposite vertices of a hexagon gives
the comparison of the forward routes from the preceding vertex. -/
theorem hexagon_of_inverse {C : Type*} [Category* C] {A B C₁ D E F : C}
    (a : A ≅ B) (b : B ≅ C₁) (c : C₁ ≅ D) (d : A ≅ E) (e : E ≅ F) (f : F ≅ D)
    (h : (f ≪≫ c.symm ≪≫ b.symm).hom = (e.symm ≪≫ d.symm ≪≫ a).hom) :
    a ≪≫ b ≪≫ c = d ≪≫ e ≪≫ f := by
  apply Iso.ext
  have t := congrArg (fun z => d.hom ≫ e.hom ≫ z ≫ b.hom ≫ c.hom) h
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.hom_inv_id_assoc] at t
  exact t.symm

/-- A path of three isomorphisms is compatible with the comparisons at its endpoints. -/
theorem three_iso_paste {C : Type*} [Category* C] {A B D E A' B' D' E' : C}
    {a : A ≅ B} {b : B ≅ D} {c : D ≅ E} {a' : A' ≅ B'} {b' : B' ≅ D'} {c' : D' ≅ E'}
    {s : A ≅ A'} {t : B ≅ B'} {u : D ≅ D'} {v : E ≅ E'}
    (x : a ≪≫ t = s ≪≫ a') (y : b ≪≫ u = t ≪≫ b') (z : c ≪≫ v = u ≪≫ c') :
    (a ≪≫ b ≪≫ c) ≪≫ v = s ≪≫ a' ≪≫ b' ≪≫ c' := by
  rw [Iso.trans_assoc, Iso.trans_assoc, z, ← Iso.trans_assoc b, y,
    Iso.trans_assoc t, ← Iso.trans_assoc a, x, Iso.trans_assoc]

end HodgeAtoms
