module

public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import all HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A morphism has `HoldsViaSome P` exactly when an étale presentation witnesses `P`. -/
theorem holdsViaSome_iff_exists {P : MorphismProperty Scheme.{u}}
    {F : SchemePresheaf.{u}} {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) :
    HoldsViaSome P q ↔ ∃ π : EtalePresentation F, P (yoneda.preimage (π.a ≫ q)) := by
  exact Iff.rfl

end HodgeAtoms.Stack
