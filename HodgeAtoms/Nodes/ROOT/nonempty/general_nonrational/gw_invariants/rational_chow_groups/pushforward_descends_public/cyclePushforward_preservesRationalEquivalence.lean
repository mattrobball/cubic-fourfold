module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Proper cycle pushforward maps the rational-equivalence subspace into
the rational-equivalence subspace of the target. -/
theorem cyclePushforward_preservesRationalEquivalence (K : Type u) [Field K] (k : ℤ)
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) :
    Submodule.map (cyclePushforward hX hY p hp k) (rationalEquivalenceSubspace K X hX k) ≤
      rationalEquivalenceSubspace K Y hY k := by
  rw [Submodule.map_le_iff_le_comap, rationalEquivalenceSubspace_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨W, hW, ν, f, rfl⟩
  exact principal_divisor_pushforward hX hY p hp k W hW ν f




end HodgeAtoms.Stack
