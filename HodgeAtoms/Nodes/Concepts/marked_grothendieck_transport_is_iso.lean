module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport.api
public import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport
import HodgeAtoms.Nodes.Concepts.pseudofunctor_grothendieck_invertible_component

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Marked transport of an isomorphism is an isomorphism. -/
@[blueprint "marked_grothendieck_transport_is_iso"]
theorem markedGrothendieckTransportIsIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {A : LocallyDiscrete C ⥤ᵖ Cat.{v₃, u₃}}
    (L : D ⥤ A.Grothendieck) (b : D ⥤ C)
    (h : L ⋙ Pseudofunctor.Grothendieck.forget A = b) {x y : D} (w : x ⟶ y) [IsIso w] :
    IsIso (markedGrothendieckTransport L b h w) := by
  subst b
  rw [markedGrothendieckTransport_fiber]
  exact pseudofunctorGrothendieckInvertibleComponent (L.map w)

end HodgeAtoms
