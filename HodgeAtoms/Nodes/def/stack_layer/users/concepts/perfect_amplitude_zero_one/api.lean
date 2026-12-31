module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one

public section

open CategoryTheory
namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Interpret amplitude in degrees zero and one as a local presentation. -/
@[blueprint "perfect_amplitude_zero_one_iff"]
theorem perfectAmplitudeZeroOne_iff (X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X))) :
    perfectAmplitudeZeroOne X K ↔ etaleLocalPerfectPresentation X K 0 1 := by
  rfl

end HodgeAtoms.Stack
