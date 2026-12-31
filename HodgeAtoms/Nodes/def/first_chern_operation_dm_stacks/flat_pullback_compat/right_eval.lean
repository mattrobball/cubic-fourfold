module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.cast_cyclePushforward_normalizedDivisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Right evaluation in the flat-pullback projection formula: the cast flat Chow
pullback of the first Chern operation on a generator is the weighted sum over
inverse-image components of the pushed normalized section divisors. -/
@[blueprint "first_chern_operation_dm_stacks_flat_pullback_right_eval"]
theorem firstChernOperationDMStacks_flatPullback_rightEval
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ)
    (Wsub : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
    (N : ℕ) (hN : 1 ≤ N) :
    let hWDM : IsDeligneMumford Wsub.1.W.toStack :=
      (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford
    let LW := restrictLineBundleToSubstack
      (ClosedSubstack.inclusionOver Y Wsub.1.W).left hY.1 hWDM L
    let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing Wsub.1.W.toStack.toSchPseudofunctor) LW N).1
    let LN : SheafOfModules.{u + 1} (structureSheaf Wsub.1.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Wsub.1.W.toStack).inv).obj LN_pow
    ∀ (hLNInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Wsub.1.W.toStack.toSchPseudofunctor) LN)
    (s : rationalSection Wsub.1.W.toStack LN)
    (hs : s ≠ zeroRationalSection Wsub.1.W.toStack LN)
    (ν : normalizationDatum Y Wsub.1)
    (φ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z},
      StackOver.Hom (Z.1.W.toStackOver X) (Wsub.1.W.toStackOver Y))
    (NZ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z},
      normalizationDatum X Z.1)
    (sZ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z},
      let PZ := rationalSectionPullbackTarget (φ Z).left
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford LN
      rationalSection Z.1.W.toStack PZ)
    (hsZ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z},
      sZ Z ≠ zeroRationalSection Z.1.W.toStack _)
    (coeff : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z} → ℚ)
    [Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z}]
    (hcycle : (flatPullbackCycleMap hX hY g hg n hn
        (flat_pullback_dimension_over_field K hX hY g hg n hn) (m - 1))
        (cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩ hY
          (show ν.source.toOver ⟶ Y.toOver from
            ν.nu ≫ ClosedSubstack.inclusionOver Y Wsub.1.W)
          (normalization_pushforward_proper Y Wsub.1 ν)
          (m - 1) (firstChernNormalizedDivisor Y Wsub.1 hWDM LN hLNInv s hs ν (m - 1))) =
        ∑ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z},
          coeff Z • cyclePushforward
            ⟨(NZ Z).sourceWhole.isDeligneMumford, (NZ Z).sourceWhole.isSeparated,
              (NZ Z).sourceWhole.isFiniteType⟩ hX
            (show (NZ Z).source.toOver ⟶ X.toOver from
              (NZ Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
            (normalization_pushforward_proper X Z.1 (NZ Z))
            ((m - 1) + (n : ℤ)) (firstChernNormalizedDivisor X Z.1
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (let PZ := rationalSectionPullbackTarget (φ Z).left
                (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
                (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford LN
              PZ)
              (isInvertible_rationalSectionPullbackTarget (φ Z).left
                (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
                (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford LN hLNInv)
              (sZ Z) (hsZ Z) (NZ Z) ((m - 1) + (n : ℤ))))
    (hdeg : (m - 1) + (n : ℤ) = m + (n : ℤ) - 1),
    (((hdeg ▸ (LinearMap.id :
        rationalChowGroup X.X ((m - 1) + (n : ℤ)) →ₗ[ℚ]
          rationalChowGroup X.X ((m - 1) + (n : ℤ)))) :
      rationalChowGroup X.X ((m - 1) + (n : ℤ)) →ₗ[ℚ]
        rationalChowGroup X.X (m + (n : ℤ) - 1)).comp
      ((rationalChowFlatPullback hX hY g hg n hn (m - 1)).comp
        (firstChernOperationDMStacks Y hY L m)))
        (Finsupp.single Wsub 1) =
      ((N : ℚ))⁻¹ • ∑ Z : {Z : IntegralClosedSubstack X //
          IsInverseImageComponent g Wsub.1 Z},
        coeff Z • (rationalChowQuotientComparison X hX (m + (n : ℤ) - 1)).exists.choose
          (Submodule.Quotient.mk (cyclePushforward
            ⟨(NZ Z).sourceWhole.isDeligneMumford, (NZ Z).sourceWhole.isSeparated,
              (NZ Z).sourceWhole.isFiniteType⟩ hX
            (show (NZ Z).source.toOver ⟶ X.toOver from
              (NZ Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
            (normalization_pushforward_proper X Z.1 (NZ Z))
            (m + (n : ℤ) - 1) (firstChernNormalizedDivisor X Z.1
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
              (let PZ := rationalSectionPullbackTarget (φ Z).left
                (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
                (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford LN
              PZ)
              (isInvertible_rationalSectionPullbackTarget (φ Z).left
                (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
                (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford LN hLNInv)
              (sZ Z) (hsZ Z) (NZ Z) (m + (n : ℤ) - 1)))) := by
  intro hWDM LW LN_pow LN hLNInv s hs ν φ NZ sZ hsZ coeff _instFintypeZ hcycle hdeg
  have hid : ∀ {a b : ℤ} (hab : a = b) (y : rationalChowGroup X.X a),
      ((hab ▸ (LinearMap.id : rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X a)) :
          rationalChowGroup X.X a →ₗ[ℚ] rationalChowGroup X.X b) y =
        cast (congrArg (rationalChowGroup X.X) hab) y := by
    intro a b hab y; cases hab; rfl
  have hcast_smul : ∀ {a b : ℤ} (h : a = b) (c : ℚ) (x : rationalChowGroup X.X a),
      cast (congrArg (rationalChowGroup X.X) h) (c • x) =
        c • cast (congrArg (rationalChowGroup X.X) h) x := by
    intro a b h c x; cases h; rfl
  have hcast_sum : ∀ {a b : ℤ} (h : a = b) {ι : Type (u + 1)} [Fintype ι]
      (f : ι → rationalChowGroup X.X a),
      cast (congrArg (rationalChowGroup X.X) h) (∑ i, f i) =
        ∑ i, cast (congrArg (rationalChowGroup X.X) h) (f i) := by
    intro a b h ι _ f; cases h; rfl
  have hcast_e : ∀ {a b : ℤ} (h : a = b)
      (c : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 a),
      cast (congrArg (rationalChowGroup X.X) h)
        ((rationalChowQuotientComparison X hX a).exists.choose
          (Submodule.Quotient.mk c)) =
        (rationalChowQuotientComparison X hX b).exists.choose
          (Submodule.Quotient.mk
            (cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) c)) := by
    intro a b h c; cases h; rfl
  have hFlat : ∀ (k : ℤ) (w : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k),
      rationalChowFlatPullback hX hY g hg n hn k
        ((rationalChowQuotientComparison Y hY k).exists.choose
          (Submodule.Quotient.mk w)) =
        (rationalChowQuotientComparison X hX (k + (n : ℤ))).exists.choose
          (Submodule.Quotient.mk
            (flatPullbackCycleMap hX hY g hg n hn
              (flat_pullback_dimension_over_field K hX hY g hg n hn) k w)) := by
    intro k w
    unfold rationalChowFlatPullback
    simp only [FlatPullback_mkQ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.mapQ_apply, Submodule.mkQ_apply]
  have hGenY : firstChernOperationDMStacks Y hY L m (Finsupp.single Wsub 1) =
      firstChernCapGenerator Y hY L Wsub.1 m := by
    unfold firstChernOperationDMStacks
    rw [Finsupp.linearCombination_single, one_smul]
  have hComparisonY := rationalChowQuotientComparison Y hY (m - 1)
  have hComparisonY_choice : hComparisonY.choose = hComparisonY.exists.choose := by
    apply hComparisonY.unique
    · exact (hComparisonY.choose_eq_iff).mp rfl
    · exact hComparisonY.exists.choose_spec
  have hIndY := (firstChernCapGenerator_eq_of_choice Y hY L Wsub.1 m N hN s hs ν).symm
  rw [hComparisonY_choice] at hIndY
  dsimp only at hIndY
  dsimp only [LinearMap.comp_apply]
  rw [hid hdeg, hGenY, ← hIndY, map_smul, hFlat, hcycle]
  rw [← Submodule.mkQ_apply]
  simp only [map_sum, map_smul]
  rw [hcast_smul hdeg, hcast_sum hdeg]
  simp only [hcast_smul hdeg, Submodule.mkQ_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro Z _
  rw [hcast_e hdeg]
  exact congrArg _ (congrArg _ (congrArg _
    (cast_cyclePushforward_firstChernNormalizedDivisor _ _ _ _ _ _ _ _ _ _ hdeg)))

end HodgeAtoms.Stack
