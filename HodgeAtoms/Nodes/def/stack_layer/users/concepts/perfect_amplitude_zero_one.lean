module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation

/-!
# Perfect objects of Tor-amplitude `[0, 1]` on a stack

New-layer restatement (pseudofunctors on all schemes of a universe `u`, no base) of the old
`perfectAmplitudeZeroOne` (stated there for stacks over `Spec ℂ`; nothing in it uses the complex
numbers).
-/

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Perfectness with Tor-amplitude contained in cohomological degrees zero and one, for the
derived object itself, with presentations only required étale locally. -/
@[blueprint "def.stack_layer.users.concepts.perfect_amplitude_zero_one"]
def perfectAmplitudeZeroOne (X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
    (K : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X))) : Prop :=
  etaleLocalPerfectPresentation X K 0 1

end HodgeAtoms.Stack
