module

public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The defining criterion for a representable open immersion. -/
theorem representableOpenImmersion_iff {X Y : SchPseudofunctor.{u}} (f : Y.StrongTrans X) :
    representableOpenImmersion X Y f ↔
      IsRepresentableWith
        (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
          IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) f := by
  rfl

end HodgeAtoms.Stack
