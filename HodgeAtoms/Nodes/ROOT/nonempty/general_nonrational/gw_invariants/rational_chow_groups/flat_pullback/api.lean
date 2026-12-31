module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The flat pullback on classes of rational cycles is the quotient map induced by the flat
cycle map. -/
theorem FlatPullback_mkQ {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n) (k : ℤ) :
    FlatPullback K hX hY f hf n hn k =
      (rationalEquivalenceSubspace K Y hY k).mapQ
        (rationalEquivalenceSubspace K X hX (k + (n : ℤ)))
        (flatPullbackCycleMap hX hY f hf n hn
          (flat_pullback_dimension_over_field K hX hY f hf n hn) k)
        (flat_pullback_preserves_rat_equiv K hX hY f hf n hn k) := by
  unfold FlatPullback
  rfl

/-- The flat cycle map is the ℚ-linear extension of its values on basis cycles. -/
theorem flatPullbackCycleMap_apply {B : Scheme.{u}} [IsLocallyNoetherian B]
    {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (hDim : ∀ (k : ℤ) (V : IntegralClosedSubstack Y),
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) → 0 ≤ k →
      ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent f V Z →
        Z.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞))
    (k : ℤ) (c : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k) :
    flatPullbackCycleMap hX hY f hf n hn hDim k c =
      Finsupp.linearCombination ℚ
        (fun V => flatPullbackBasisCycle hX hY f hf n hn k V.1 V.2.1 V.2.2
          (hDim k V.1 V.2.1 V.2.2)) c := rfl

/-- If no integral closed substack `Z` of `X` is a component of the flat inverse image of
`V` along `f`, the basis cycle of `V` vanishes. -/
theorem flatPullbackBasisCycle_eq_zero_of_forall_not {B : Scheme.{u}} [IsLocallyNoetherian B]
    {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (hDim : ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent f V Z →
      Z.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞))
    (hempty : ∀ Z : IntegralClosedSubstack X, ¬ IsInverseImageComponent f V Z) :
    flatPullbackBasisCycle hX hY f hf n hn k V hV hk hDim = 0 := by
  classical
  have : IsEmpty {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z} :=
    ⟨fun Z => hempty Z.1 Z.2⟩
  have := inverse_image_components_finite hX hY f hf V
  have : Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z} :=
    Fintype.ofFinite _
  unfold flatPullbackBasisCycle
  simp only [Finset.univ_eq_empty, Finset.sum_empty]

/-- The flat pullback basis cycle is the sum over the reduced inverse-image components,
weighted by their generic lengths. -/
theorem flatPullbackBasisCycle_apply {B : Scheme.{u}} [IsLocallyNoetherian B]
    {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (hDim : ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent f V Z →
      Z.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞))
    [Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z}] :
    flatPullbackBasisCycle hX hY f hf n hn k V hV hk hDim =
      ∑ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z},
        Finsupp.single ⟨Z.1, hDim Z.1 Z.2, add_nonneg hk (Int.natCast_nonneg n)⟩
          (Classical.choose (inverse_image_length_exists hX hY f V Z.1 Z.2)) := by
  unfold flatPullbackBasisCycle
  dsimp only
  apply Finset.sum_congr
  · ext x
    simp
  · intro Z _
    rfl

end HodgeAtoms.Stack
