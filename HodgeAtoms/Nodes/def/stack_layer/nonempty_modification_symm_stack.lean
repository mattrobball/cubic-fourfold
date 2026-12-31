module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Modifications between strong transformations into a stack in groupoids can be reversed. -/
@[blueprint "nonempty_modification_symm_stack"]
theorem nonempty_modification_symm_stack {F : SchPseudofunctor.{u}} {G : StackInGroupoids.{u}}
    {η₁ η₂ : F.StrongTrans G.toSchPseudofunctor}
    (h : Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂)) :
    Nonempty (Pseudofunctor.StrongTrans.Modification η₂ η₁) :=
  nonempty_modification_symm (fun a => G.isGroupoid a.as.unop) h

end HodgeAtoms.Stack
