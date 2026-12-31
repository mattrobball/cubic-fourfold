module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Fppf torsors under a group object over a base scheme

Stacks Project, tag 0497 (fppf torsor) and tag 04UV (objects of `[P/G]`), over any base scheme `S`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- An fppf `G`-torsor `π : E ⟶ T` in `Over S`: the `G`-action on `E` is over `T`; `E ⟶ T` is
flat, surjective and locally of finite presentation; and `G ×_S E ⟶ E ×_T E`,
`(g, e) ↦ (g • e, e)`, is an isomorphism. -/
@[blueprint "def.stack_layer.quotient_stack.fppf_torsor"]
class IsFppfGTorsor {S : Scheme.{u}} {G T E : Over S} [GrpObj G] [ModObj G E] (π : E ⟶ T) :
    Prop where
  actOver : γ[G, E] ≫ π = snd G E ≫ π
  isFlat : Flat π.left
  isSurjective : Surjective π.left
  locallyOfFinitePresentation : LocallyOfFinitePresentation π.left
  isTorsorIso : IsIso (fppfTorsorMap π actOver)

attribute [instance] IsFppfGTorsor.isFlat IsFppfGTorsor.isSurjective
  IsFppfGTorsor.locallyOfFinitePresentation IsFppfGTorsor.isTorsorIso

end HodgeAtoms.Stack
