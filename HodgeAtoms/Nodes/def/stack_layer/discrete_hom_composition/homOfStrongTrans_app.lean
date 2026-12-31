module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v u

attribute [local instance] CategoryTheory.uliftCategory

/-- The value of `homOfStrongTrans m` at a section is the underlying point of the
object that the component functor of `m` sends the section to. -/
theorem homOfStrongTrans_app {C : Type u} [Category.{v} C] {X Y : Cᵒᵖ ⥤ Type w}
    (m : (Pseudofunctor.ofPresheaf.{w + 1} X).StrongTrans (Pseudofunctor.ofPresheaf.{w + 1} Y))
    (c : Cᵒᵖ) (x : X.obj c) :
    (homOfStrongTrans m).app c x =
      Pseudofunctor.ofPresheaf.objEquiv c ((m.app ⟨c⟩).toFunctor.obj ⟨⟨x⟩⟩) := by
  rfl

end HodgeAtoms.Stack
