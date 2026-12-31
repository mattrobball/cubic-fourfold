module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits

theorem twoFibrePair_of_coherence {A B C T : Type*} [Category A] [Category B] [Category C] [Category T]
    (p : A ⥤ B) (q : C ⥤ B) (h : T ⥤ B)
    (u : CategoricalPullback p q) (x : CategoricalPullback p h) (z : CategoricalPullback q h)
    (a : u.fst ≅ x.fst) (b : z.fst ⟶ u.snd) (e : x.snd ≅ z.snd)
    (he : z.iso.hom = q.map b ≫ u.iso.inv ≫ p.map a.hom ≫ x.iso.hom ≫ h.map e.hom) :
    Nonempty ((⟨x.fst, z.fst, x.iso ≪≫ h.mapIso e ≪≫ z.iso.symm⟩ : CategoricalPullback p q) ⟶ u) := by
  refine ⟨⟨a.inv, b, ?_⟩⟩
  have d : z.iso.hom ≫ h.map e.inv ≫ x.iso.inv ≫ p.map a.inv ≫ u.iso.hom = q.map b := by
    rw [he]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← d]
  simp only [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack
