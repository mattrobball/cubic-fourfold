module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# The rational cycle groups of a Deligne–Mumford stack

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`rationalCycleGroupDMStack` (stated there over `Spec ℂ`; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The rational `k`-cycle group of a stack `X` over `B` that is Deligne–Mumford, separated and of
finite type over `B`. Its basis is indexed by the integral closed substacks of `X` of dimension
`k`; for an index `W`, the cycle `[W]` is the finitely supported function `Finsupp.single W 1`. The
index condition includes `0 ≤ k`, so the group has no generators in negative degree; if `X` is
empty, there are no integral closed substacks to index the group either. -/
@[blueprint "def.stack_layer.users.dm_stacks.rational_cycle_group_dm_stack"]
abbrev rationalCycleGroupDMStack {B : Scheme.{u}} (X : StackOver B)
    (_hDM : IsDeligneMumford X.X)
    (_hSeparated : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (_hFiniteType : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) : Type (u + 1) :=
  {W : IntegralSubstack.IntegralClosedSubstack X //
    W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} →₀ ℚ

end HodgeAtoms.Stack
