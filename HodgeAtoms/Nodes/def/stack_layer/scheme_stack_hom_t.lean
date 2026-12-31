module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- For schemes `S` and `T` and a morphism `f : S ⟶ T`, the canonical arrow in the
CoGrothendieck category of `schemeStack T` from the point `⟨S, ⟨⟨f⟩⟩⟩` represented by `f`
to the identity point `⟨T, ⟨⟨𝟙 T⟩⟩⟩`, lying over `f`. -/
@[blueprint "scheme_stack_hom_t"]
def schemeStackHomT {T : Scheme.{u}} (S : Scheme.{u}) (f : S ⟶ T) :
    (⟨S, ⟨⟨f⟩⟩⟩ : ∫ᶜ (schemeStack T).toSchPseudofunctor) ⟶ ⟨T, ⟨⟨𝟙 T⟩⟩⟩ :=
  ⟨f, eqToHom (ULift.ext (Discrete.ext (Category.comp_id f).symm))⟩

end HodgeAtoms.Stack
