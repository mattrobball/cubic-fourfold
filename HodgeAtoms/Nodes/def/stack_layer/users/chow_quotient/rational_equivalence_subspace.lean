module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# The rational-equivalence subspace of rational cycles on a Deligne–Mumford stack

New-layer restatement (stacks over `Spec K` for a field `K`, any universe `u`) of the old
`rationalEquivalenceSubspace` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers; the field base is the one proper pushforward of cycles and principal divisors
need).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The rational-equivalence subspace `R_k(X)_ℚ` of a separated finite-type Deligne–Mumford stack
`X` over a field `K`, in integer degree `k`: the `ℚ`-span inside the rational `k`-cycle group
`Z_k(X)_ℚ` of the cycles `(ι ∘ ν)_* div_S(f)`, where `W` ranges over the integral closed substacks
of `X` of dimension `k + 1`, `ν : S ⟶ W` over all normalization data of `W` (none is selected),
`f` over the units of the function field `κ(W)`, `div_S(f)` is the principal divisor of `f` on `S`
and `(ι ∘ ν)_*` is proper pushforward along the composite `S ⟶ W ⟶ X` over `K`. -/
@[blueprint "def.stack_layer.users.chow_quotient.rational_equivalence_subspace"]
def rationalEquivalenceSubspace (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (k : ℤ) :
    Submodule ℚ (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k) :=
  Submodule.span ℚ
    { z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k |
      ∃ (W : IntegralClosedSubstack X)
        (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
        (ν : normalizationDatum X W)
        (f : (substackFunctionField X W)ˣ),
        z = cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩
          hX
          (show ν.source.toOver ⟶ X.toOver from ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
          (normalization_pushforward_proper X W ν)
          k
          (principalDivisor K X k W hW ν f) }

