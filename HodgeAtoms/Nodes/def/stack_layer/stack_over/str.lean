module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

/-! # The structure map of an object of a stack over `S` -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a stack `𝒳` over `S` and an object `x` of `𝒳` over a scheme `T`, the morphism `T ⟶ S`
that the structure morphism `𝒳 ⟶ h_S` sends `x` to. -/
@[blueprint "def.stack_layer.stack_over.str"]
def StackOver.str {S : Scheme.{u}} (𝒳 : StackOver S) {T : Scheme.{u}}
    (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))) : T ⟶ S :=
  pt (yoneda.obj S) ((𝒳.toBase.app (.mk (op T))).toFunctor.obj x)

end HodgeAtoms.Stack
