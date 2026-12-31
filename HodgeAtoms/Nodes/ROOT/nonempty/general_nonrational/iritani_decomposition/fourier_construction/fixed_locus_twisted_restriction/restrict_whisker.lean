module
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory Bicategory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- Restriction along a map of charts commutes with applying an
isomorphism in the target. -/
theorem bigJFixed_restrict_whisker {B : Type*} [Bicategory B] {U V W X : B}
    (w : V ⟶ U) {k : U ⟶ W} {k' : V ⟶ W} (D : w ≫ k ≅ k')
    {p q : W ⟶ X} (a : p ≅ q) :
    w ◁ k ◁ a.hom ≫ (α_ w k q).inv ≫ D.hom ▷ q =
      ((α_ w k p).inv ≫ D.hom ▷ p) ≫ k' ◁ a.hom := by
  rw [Category.assoc, ← whisker_exchange]
  bicategory

end HodgeAtoms.Stack
