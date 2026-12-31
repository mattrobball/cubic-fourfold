module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits

theorem twoFibrePair_hom {A B C T : Type*} [Category A] [Category B] [Category C] [Category T]
    (p : A ⥤ B) (q : C ⥤ B) (h : T ⥤ B)
    {x x' : CategoricalPullback p h} {z z' : CategoricalPullback q h}
    (m : x ⟶ x') (n : z ⟶ z') (e : x.snd ≅ z.snd) (e' : x'.snd ≅ z'.snd)
    (he : m.snd ≫ e'.hom = e.hom ≫ n.snd) :
    Nonempty ((⟨x.fst, z.fst, x.iso ≪≫ h.mapIso e ≪≫ z.iso.symm⟩ : CategoricalPullback p q) ⟶
      (⟨x'.fst, z'.fst, x'.iso ≪≫ h.mapIso e' ≪≫ z'.iso.symm⟩ : CategoricalPullback p q)) := by
  refine ⟨⟨m.fst, n.fst, ?_⟩⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [CategoricalPullback.Hom.w_assoc, ← Category.assoc (h.map m.snd),
    ← h.map_comp, he, h.map_comp, Category.assoc, CategoricalPullback.Hom.w']

end HodgeAtoms.Stack
