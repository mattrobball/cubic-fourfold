module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- For a property `P` of morphisms of schemes, a morphism `q : F ⟶ h_T` from a presheaf of sets
on all schemes to the functor of points of a scheme `T` satisfies `HoldsViaEvery P` when for every
étale presentation `a : h_U ⟶ F` of `F`, the morphism of schemes `U ⟶ T` corresponding to
`a ≫ q` under the Yoneda lemma has `P`. -/
@[blueprint "def.stack_layer.holds_via_every_etale_presentation"]
def HoldsViaEvery (P : MorphismProperty Scheme.{u}) : BaseHomProperty.{u} :=
  fun _ _ q => ∀ π : EtalePresentation _, P (yoneda.preimage (π.a ≫ q))

end HodgeAtoms.Stack
