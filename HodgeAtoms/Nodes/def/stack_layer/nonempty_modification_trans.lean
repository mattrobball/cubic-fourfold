module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Existence of a modification between strong transformations is transitive. -/
@[blueprint "nonempty_modification_trans"]
theorem nonempty_modification_trans {B C : Type*} [Bicategory B] [Bicategory C]
    {F G : Pseudofunctor B C} {η₁ η₂ η₃ : F.StrongTrans G}
    (h₁ : Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂))
    (h₂ : Nonempty (Pseudofunctor.StrongTrans.Modification η₂ η₃)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₃) :=
  ⟨Pseudofunctor.StrongTrans.Modification.vcomp h₁.some h₂.some⟩

end HodgeAtoms.Stack
