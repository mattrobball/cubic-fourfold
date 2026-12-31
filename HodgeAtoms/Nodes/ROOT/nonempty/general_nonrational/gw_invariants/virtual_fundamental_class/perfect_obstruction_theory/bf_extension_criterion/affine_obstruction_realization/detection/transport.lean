module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Basic

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Injectivity of evaluation is invariant under isomorphic comparisons. -/
public theorem evaluation_injective_of_iso
    {A B : Type*} [Category* A] [Category* B] (P : A ⥤ B)
    (L : A) {M M' : A} {N N' : B} (a : M ≅ M') (b : N ≅ N')
    (u : P.obj M ⟶ N) (v : P.obj M' ⟶ N') (h : P.map a.hom ≫ v = u ≫ b.hom)
    (hu : Function.Injective (fun ξ : L ⟶ M => P.map ξ ≫ u)) :
    Function.Injective (fun ξ : L ⟶ M' => P.map ξ ≫ v) := by
  have fac : ∀ ξ : L ⟶ M',
      (P.map (ξ ≫ a.inv) ≫ u) ≫ b.hom = P.map ξ ≫ v := by
    intro ξ
    rw [Category.assoc, ← h, ← P.map_comp_assoc, Category.assoc, a.inv_hom_id, Category.comp_id]
  intro ξ η he
  apply (cancel_mono a.inv).mp
  apply hu
  exact (cancel_mono b.hom).mp ((fac ξ).trans (he.trans (fac η).symm))

end HodgeAtoms.Stack
