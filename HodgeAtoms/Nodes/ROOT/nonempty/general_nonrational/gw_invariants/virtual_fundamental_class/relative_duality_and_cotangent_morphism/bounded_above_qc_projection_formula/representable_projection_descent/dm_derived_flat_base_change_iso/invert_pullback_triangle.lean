module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

theorem invertPullbackTriangle {C : Type*} [Category* C] {A B D E F G : C}
    (i : A ⟶ B) (j : B ⟶ D) (k : D ≅ E) (l : E ≅ F) (m : A ≅ G) (n : G ≅ F)
    (h : i ≫ j ≫ k.hom ≫ l.hom = m.hom ≫ n.hom) :
    l.inv ≫ k.inv = n.inv ≫ m.inv ≫ i ≫ j := by
  apply (cancel_epi (m.hom ≫ n.hom)).mp
  conv_lhs => rw [← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms.SchemeEtaleZariski
