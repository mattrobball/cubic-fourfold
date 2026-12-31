module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe v u v₁ u₁

namespace HodgeAtoms.Stack

/-- A category-valued pseudofunctor on the opposite of a category has groupoid fibres when
every fibre category is a groupoid. -/
@[blueprint "def.stack_layer.groupoid_valued"]
def IsGroupoidValued {B : Type u} [Category.{v} B]
    (X : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}) : Prop :=
  ∀ T : B, IsGroupoid (X.obj ⟨op T⟩)

end HodgeAtoms.Stack
