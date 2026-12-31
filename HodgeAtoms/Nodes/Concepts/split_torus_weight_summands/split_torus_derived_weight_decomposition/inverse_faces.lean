module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section
open CategoryTheory
namespace HodgeAtoms

/-- Reverse the transported cocycle and express it between the composite
pullback objects, using transitivity of the face identifications. -/
theorem inverse_face_cocycle {C : Type*} [Category* C] {M B R M' B' R' : C}
    (m : M ≅ M') (b : B ≅ B') (r : R ≅ R')
    (a : M' ≅ B') (d : B' ≅ R') (t : M' ≅ R') (ht : t.hom = a.hom ≫ d.hom)
    (u : M ≅ M) (v : B ≅ B) (w : R ≅ R) :
    let x := r ≪≫ t.symm ≪≫ m.symm
    let y := r ≪≫ d.symm ≪≫ b.symm
    x.hom ≫ u.hom ≫ x.inv = w.hom ≫ y.hom ≫ v.hom ≫ y.inv →
    m.inv ≫ u.inv ≫ m.hom ≫ t.hom =
      (a.hom ≫ b.inv ≫ v.inv ≫ b.hom) ≫ d.hom ≫ r.inv ≫ w.inv ≫ r.hom := by
  intro x y h
  have ht' : t = a ≪≫ d := Iso.ext ht
  have he : (x ≪≫ u ≪≫ x.symm).inv = (w ≪≫ y ≪≫ v ≪≫ y.symm).inv :=
    (Iso.inv_eq_inv _ _).mpr h
  have h' := congrArg (fun f : R ⟶ R => (t.hom ≫ r.inv) ≫ f ≫ r.hom) he
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc] at h'
  simp only [x, y, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, ht',
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id] at h' ⊢
  exact h'

end HodgeAtoms
