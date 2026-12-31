module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# The action-graph map of a group object acting over a base

For a scheme `S`, a group object `G` of `Sch/S = Over S` acting on `E` in `Sch/S`, and a map
`π : E ⟶ T` in `Sch/S` over which the action is defined, the map `G ×_S E ⟶ E ×_T E`,
`(g, e) ↦ (g • e, e)`. A piece of the quotient stack `[P/G]` on `Sch/S` (Stacks Project, tag 04UV).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- For a scheme `S`, a group object `G` of `Over S` acting on `E`, and `π : E ⟶ T` in `Over S`
with the action over `T`, the morphism of schemes `G ×_S E ⟶ E ×_T E`, `(g, e) ↦ (g • e, e)`. -/
@[blueprint "def.stack_layer.quotient_stack.fppf_torsor_map"]
def fppfTorsorMap {S : Scheme.{u}} {G T E : Over S} [GrpObj G] [ModObj G E] (π : E ⟶ T)
    (h : γ[G, E] ≫ π = snd G E ≫ π) :
    (G ⊗ E).left ⟶ pullback π.left π.left :=
  pullback.lift γ[G, E].left (snd G E).left (by
    rw [← Over.comp_left, ← Over.comp_left, h])

end HodgeAtoms.Stack
