module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_self_pullback_quasiCompact
import StacksFrontier.AlgebraicGeometry.Morphisms.Surjective.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Quasi-compactness of the underlying morphism of an fppf torsor

If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` with `G ⟶ S` quasi-compact, then the
underlying morphism of schemes `π.left : E ⟶ T` is quasi-compact. No quasi-compactness of
`E` or `T` is assumed: quasi-compactness descends along the open surjective morphism
`π.left` itself from its self base change `E ×_T E ⟶ E`, which is quasi-compact because the
torsor identifies it with a projection from `G ×_S E`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- If `π : E ⟶ T` is an fppf `G`-torsor in `Over S` with `G ⟶ S` quasi-compact, then the
underlying morphism `π.left` is quasi-compact. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.fppf_torsor_left_quasiCompact"]
theorem fppfTorsor_left_quasiCompact {G T E : Over S} [GrpObj G] [ModObj G E]
    (π : E ⟶ T) [IsFppfGTorsor (G := G) π] [QuasiCompact G.hom] :
    QuasiCompact π.left := by
  haveI : QuasiCompact (pullback.snd π.left π.left) :=
    fppfTorsor_selfPullback_quasiCompact (G := G) π
  exact Stacks.AlgebraicGeometry.quasiCompact_of_isOpenMap_surjective_baseChange π.left π.left
    (Scheme.Hom.isOpenMap π.left)

end HodgeAtoms.Stack
