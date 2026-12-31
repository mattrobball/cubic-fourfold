module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The full cycle map sends rational equivalences to rational equivalences. -/
@[blueprint "dm_stack_flat_pullback_preserves_rat_equiv"]
theorem flat_pullback_preserves_rat_equiv
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) :
    rationalEquivalenceSubspace K Y hY k ≤
      (rationalEquivalenceSubspace K X hX (k + (n : ℤ))).comap (flatPullbackCycleMap hX hY f hf n hn (flat_pullback_dimension_over_field K hX hY f hf n hn) k) := by
  classical
  by_cases hk : 0 ≤ k
  · rw [rationalEquivalenceSubspace_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨W, hW, ν, r, rfl⟩
    change (flatPullbackCycleMap hX hY f hf n hn (flat_pullback_dimension_over_field K hX hY f hf n hn) k) _ ∈
      rationalEquivalenceSubspace K X hX (k + (n : ℤ))
    obtain ⟨N, s, m, hd, _, heq⟩ :=
      flat_pullback_normalized_divisor K hX hY f hf n hn k hk W hW ν r
    rw [heq]
    apply Submodule.sum_mem
    intro Z _
    apply Submodule.smul_mem
    rw [rationalEquivalenceSubspace_eq]
    exact Submodule.subset_span ⟨Z.1, hd Z, N Z, s Z, rfl⟩
  · intro c _
    have hc : c = 0 := by
      ext V
      exact False.elim (hk V.2.2)
    simpa [hc]

end HodgeAtoms.Stack
