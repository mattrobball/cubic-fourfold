module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Groupoid
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- If the values of `G` are groupoids, existence of a modification between strong
transformations into `G` is symmetric. -/
@[blueprint "nonempty_modification_symm"]
theorem nonempty_modification_symm {B : Type*} [Bicategory B] {F G : Pseudofunctor B Cat}
    {η₁ η₂ : F.StrongTrans G} (hG : ∀ a, IsGroupoid (G.obj a))
    (h : Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification η₂ η₁) := by
  obtain ⟨Γ⟩ := h
  have := hG
  let a : F ⟶ G := η₁
  let b : F ⟶ G := η₂
  let Γ' : a ⟶ b := ⟨Γ⟩
  exact ⟨(inv Γ').as⟩

end HodgeAtoms.Stack
