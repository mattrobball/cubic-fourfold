module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.UniformMulAction
public import TauCeti.RingTheory.Nagata

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Normalization data, generic lengths, and the dimension formula exist for every
reduced inverse-image component. -/
@[blueprint "flat_pullback_normalized_divisor_choices"]
theorem flat_pullback_normalized_divisor_choices
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    ∃ (N : ∀ Z : C, normalizationDatum X Z.1)
      (m : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥),
      ∀ Z, HasFlatPullbackLength f W Z.1 (m Z) := by
  classical
  haveI : Finite {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z} :=
    inverse_image_components_finite hX hY f hf W
  haveI : Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z} :=
    Fintype.ofFinite _
  have hN : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      Nonempty (normalizationDatum X Z.1) := fun Z => dmStackNormalization_exists K X Z.1
  have N : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      normalizationDatum X Z.1 := fun Z => Classical.choice (hN Z)
  have hm : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      ∃ m : ℚ, HasFlatPullbackLength f W Z.1 m := fun Z =>
    inverse_image_length_exists hX hY f W Z.1 Z.2
  choose m hlen using hm
  have hk1 : 0 ≤ k + 1 := by omega
  have hV : W.dimension = WithBot.some (Int.toNat (k + 1) : ℕ∞) := by
    rw [hW, if_pos hk1]
    rfl
  have hd : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z},
      Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥ := by
    intro Z
    have hdim := flat_pullback_dimension_over_field K hX hY f hf n hn (k + 1) W hV hk1 Z.1 Z.2
    have hkn : 0 ≤ k + (n : ℤ) + 1 := by
      have hn' : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      omega
    have e : k + 1 + (n : ℤ) = k + (n : ℤ) + 1 := by ring
    rw [e] at hdim
    rw [if_pos hkn]
    exact hdim
  exact ⟨N, m, hd, hlen⟩

end HodgeAtoms.Stack
