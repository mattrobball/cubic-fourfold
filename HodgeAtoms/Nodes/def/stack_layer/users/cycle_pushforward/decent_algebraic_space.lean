module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Decent algebraic spaces

New-layer restatement (algebraic spaces over all schemes of a universe `u`, TauCeti's `AlgSpace`,
no base) of the old `decentAlgebraicSpace` (stated there over `Spec ℂ` for the coarse space of an
integral closed substack; nothing in it uses the complex numbers or that context).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An algebraic space `M` is decent when, for every point `x` of `|M|`, every field `K` and every
morphism `α : Spec K ⟶ M` whose image point is `x`, the morphism `α` is quasi-compact. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.decent_algebraic_space"]
def decentAlgebraicSpace (M : AlgSpace.{u}) : Prop :=
  ∀ (x : Points M.obj) (K : Type u) [Field K]
    (α : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (ofAlgSpace M)),
    (∃ p : Points (yoneda.obj (Spec (.of K))), Points.map (homOfStrongTrans α) p = x) →
    dmFiniteTypeProperStacks.IsQuasiCompactStackHom α

end HodgeAtoms.Stack
