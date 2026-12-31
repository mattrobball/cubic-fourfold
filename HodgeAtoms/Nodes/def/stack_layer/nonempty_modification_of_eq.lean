module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Equal strong transformations are related by a modification. -/
@[blueprint "nonempty_modification_of_eq"]
theorem nonempty_modification_of_eq {B C : Type*} [Bicategory B] [Bicategory C]
    {F G : Pseudofunctor B C} {η₁ η₂ : F.StrongTrans G} (h : η₁ = η₂) :
    Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂) := by
  subst h; exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩

end HodgeAtoms.Stack
