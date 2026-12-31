module

public import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport
import all HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Over the actual projection of the lifted functor, marked transport is its fibre map. -/
theorem markedGrothendieckTransport_fiber {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {A : LocallyDiscrete C ⥤ᵖ Cat.{v₃, u₃}}
    (L : D ⥤ A.Grothendieck) {x y : D} (w : x ⟶ y) :
    markedGrothendieckTransport L (L ⋙ Pseudofunctor.Grothendieck.forget A) rfl w =
      (L.map w).fiber := by rfl

end HodgeAtoms
