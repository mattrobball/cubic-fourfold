module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid

open CategoryTheory
namespace HodgeAtoms.Stack

public section

/-- A leg in a groupoid can be lifted through an equivalence with its image
prescribed after a change of target. -/
theorem exists_preimage_restriction {C D : Type*} [Category* C] [Category* D]
    (G : C ≌ D) (h : IsGroupoid D) (p q : C) {t : D}
    (v : G.functor.obj p ⟶ t) (r : G.functor.obj q ⟶ t) :
    ∃ e : p ≅ q, G.functor.map e.inv ≫ v = r := by
  let a := @asIso _ _ _ _ v (IsGroupoid.all_isIso v)
  let b := @asIso _ _ _ _ r (IsGroupoid.all_isIso r)
  refine ⟨G.fullyFaithfulFunctor.preimageIso (a ≪≫ b.symm), ?_⟩
  rw [Functor.FullyFaithful.preimageIso_inv, Functor.FullyFaithful.map_preimage]
  change (b.hom ≫ a.inv) ≫ a.hom = b.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end
end HodgeAtoms.Stack
