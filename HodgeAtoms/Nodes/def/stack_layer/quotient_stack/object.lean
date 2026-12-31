module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor

/-!
# Objects of the quotient stack `[P/G]` over an object of `Sch/S`

Stacks Project, tag 04UV, over any base scheme `S`: the fibre of `[P/G]` over `T` in `Sch/S`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- An object of `[P/G]` over `T` in `Over S`: an fppf `G`-torsor `π : E ⟶ T` in `Over S` together
with a `G`-equivariant map `eps : E ⟶ P` in `Over S`. -/
@[blueprint "def.stack_layer.quotient_stack.object"]
structure QuotientStackObj {S : Scheme.{u}} (G P T : Over S) [GrpObj G] [ModObj G P] where
  /-- The total space of the torsor. -/
  E : Over S
  /-- The torsor's map to the base `T`. -/
  π : E ⟶ T
  /-- The left action of `G` on `E`. -/
  act : ModObj (M := G) E
  /-- `π` is an fppf `G`-torsor for this action. -/
  isTorsor : @IsFppfGTorsor S G T E _ act π
  /-- The equivariant map to `P`. -/
  eps : E ⟶ P
  /-- `eps` is `G`-equivariant. -/
  isEquivariant : letI := act; IsModHom G eps

attribute [instance] QuotientStackObj.act QuotientStackObj.isTorsor
  QuotientStackObj.isEquivariant

end HodgeAtoms.Stack
