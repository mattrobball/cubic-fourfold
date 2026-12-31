module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_hodge_bridge
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack

/-!
# Existence of coarse moduli spaces (Keel--Mori)

New-layer restatement (stacks over a separated Noetherian base scheme `S`, any universe `u`;
algebraic spaces are TauCeti's `AlgSpace` over `S`) of the old `coarseModuliSpace_exists` (stated
there over `Spec ℂ`). Separatedness is used to obtain finite inertia, quasi-compactness to obtain
one finite-type quotient chart, and local Noetherianity for finite type of the coarse spaces. The
statement is assembled from finite inertia, an étale finite-quotient chart, the coarse space of that
quotient, and descent along the chart.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A Deligne--Mumford stack `X`, separated and of finite type over a separated Noetherian scheme
`S`, admits a coarse moduli space: an algebraic space `M` over `S`, whose stack is separated and of
finite type over `S`, with a morphism `π : X ⟶ M` over `S` that is a coarse moduli space of `X`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.coarse_moduli_space_exists"]
theorem coarseModuliSpace_exists {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S)
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    ∃ (M : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom X (StackOver.ofAlgSpace M)),
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) ∧
      coarseModuliSpaceDMStack X hDM hSep hFT M.left π.left := by
  exact StacksKeelMoriHodgeBridge.coarseModuliSpace_exists_of_compact_locallyNoetherian X hDM hSep hFT

end HodgeAtoms.Stack
