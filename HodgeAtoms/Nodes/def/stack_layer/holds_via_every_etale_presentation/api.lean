module

public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation
import all HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The property holds via every presentation precisely when it holds on each presentation. -/
theorem holdsViaEvery_iff_forall {P : MorphismProperty Scheme.{u}}
    {F : SchemePresheaf.{u}} {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) :
    HoldsViaEvery P q ↔ ∀ π : EtalePresentation F, P (yoneda.preimage (π.a ≫ q)) :=
  Iff.rfl

end HodgeAtoms.Stack
