module
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import all HodgeAtoms.Nodes.«def».stack_layer.spec_of_field

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IsSpecOfField

universe u

/-- A scheme is the spectrum of a field precisely when it is isomorphic to such a spectrum. -/
theorem iff (S : Scheme.{u}) :
    IsSpecOfField S ↔ ∃ K : CommRingCat.{u}, IsField K ∧ Nonempty (S ≅ Spec K) := by
  rfl

/-- The spectrum of a field is a field spectrum. -/
theorem ofSpec (K : CommRingCat.{u}) (hK : IsField K) : IsSpecOfField (Spec K) :=
  (iff _).2 ⟨K, hK, ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack.IsSpecOfField
