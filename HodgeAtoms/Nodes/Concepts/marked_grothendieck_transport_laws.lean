module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport.api
public import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe v₁ v₂ v₃ u₁ u₂ u₃

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The marked fibre arrows of a lifted functor have the identity and
composition laws of the indexed category, including the transports
for the specified base functor. -/
@[blueprint "marked_grothendieck_transport_laws"]
theorem markedGrothendieckTransportLaws {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {A : LocallyDiscrete C ⥤ᵖ Cat.{v₃,u₃}}
    (L : D ⥤ A.Grothendieck) (b : D ⥤ C)
    (h : L ⋙ Pseudofunctor.Grothendieck.forget A = b) :
    let mark (x : D) := congrArg (fun c : C => A.obj ⟨c⟩) (Functor.congr_obj h x)
    let T (x : D) := (eqToHom (mark x)).toFunctor.obj (L.obj x).fiber
    (∀ x : D, markedGrothendieckTransport L b h (𝟙 x) =
      eqToHom (congrArg (fun k : b.obj x ⟶ b.obj x => (A.map k.toLoc).toFunctor.obj (T x)) (b.map_id x)) ≫
      (A.mapId ⟨b.obj x⟩).hom.toNatTrans.app (T x)) ∧
    ∀ {x y z : D} (f : x ⟶ y) (g : y ⟶ z), markedGrothendieckTransport L b h (f ≫ g) =
      eqToHom (congrArg (fun k : b.obj x ⟶ b.obj z => (A.map k.toLoc).toFunctor.obj (T x)) (b.map_comp f g)) ≫
      (A.mapComp (b.map f).toLoc (b.map g).toLoc).hom.toNatTrans.app (T x) ≫
      (A.map (b.map g).toLoc).toFunctor.map (markedGrothendieckTransport L b h f) ≫
      markedGrothendieckTransport L b h g := by
  subst b
  intro mark T
  constructor
  · intro x
    simp only [markedGrothendieckTransport_fiber]
    exact Pseudofunctor.Grothendieck.Hom.congr (L.map_id x)
  · intro x y z f g
    simp only [markedGrothendieckTransport_fiber]
    exact Pseudofunctor.Grothendieck.Hom.congr (L.map_comp f g)

end HodgeAtoms
