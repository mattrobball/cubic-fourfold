module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

@[expose] public noncomputable section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u

/-- The strong transformation `Pseudofunctor.ofPresheafMap α` as a 1-morphism of the bicategory of
pseudofunctors, with the fibres in the universe of stacks. It is an `abbrev` because it only names
the type at which `≫`, `≅` and whiskering are read. -/
@[blueprint "discrete_pseudofunctor_hom"]
abbrev ofPresheafHom {C : Type u} [Category.{v} C] {P Q : Cᵒᵖ ⥤ Type w} (α : P ⟶ Q) :
    Pseudofunctor.ofPresheaf.{w + 1} P ⟶ Pseudofunctor.ofPresheaf.{w + 1} Q :=
  Pseudofunctor.ofPresheafMap.{w + 1} α

end HodgeAtoms.Stack
