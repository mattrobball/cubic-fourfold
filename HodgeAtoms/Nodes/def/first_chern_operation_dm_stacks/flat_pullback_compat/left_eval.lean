module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.per_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Left evaluation in the flat-pullback projection formula: the first Chern
operation of `pL` on the flat pullback cycle of a generator is the weighted sum
over inverse-image components of the pushed normalized section divisors. -/
@[blueprint "first_chern_operation_dm_stacks_flat_pullback_left_eval"]
theorem firstChernOperationDMStacks_flatPullback_leftEval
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
    let pL := rationalSectionPullbackTarget g.left hX.1 hY.1 L
    let hpL := isInvertible_rationalSectionPullbackTarget g.left hX.1 hY.1 L hL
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
    (φ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z},
      StackOver.Hom (Z.1.W.toStackOver X) (Wsub.1.W.toStackOver Y))
    (hcomm : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z},
      Nonempty
        (((show Z.1.W.toStack.toSchPseudofunctor ⟶ Wsub.1.W.toStack.toSchPseudofunctor from
            (φ Z).left) ≫
          (show Wsub.1.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y Wsub.1.W).left)) ≅
        ((show Z.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.1.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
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
    (hlen : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z},
      HasFlatPullbackLength g Wsub.1 Z.1 (coeff Z))
    [Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z}],
    ((@firstChernOperationDMStacks K _ X hX pL hpL (m + (n : ℤ))).comp
        (flatPullbackCycleMap hX hY g hg n hn
          (flat_pullback_dimension_over_field K hX hY g hg n hn) m))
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
  intro pL hpL hWDM LW LN_pow LN hLNInv φ hcomm NZ sZ hsZ coeff hlen _instFintypeZ
  dsimp only [LinearMap.comp_apply]
  rw [flatPullbackCycleMap_apply, Finsupp.linearCombination_single, one_smul,
    flatPullbackBasisCycle_apply hX hY g hg n hn m Wsub.1 Wsub.2.1 Wsub.2.2
      (flat_pullback_dimension_over_field K hX hY g hg n hn m Wsub.1 Wsub.2.1 Wsub.2.2),
    map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro Z _
  refine firstChernOperationDMStacks_flatPullback_perComponent hX hY g hg n hn L m Wsub N hN
    hLNInv Z (φ Z) (hcomm Z) (NZ Z) (sZ Z) (hsZ Z) (coeff Z) (hlen Z) ?_ ?_
  · exact flat_pullback_dimension_over_field K hX hY g hg n hn m Wsub.1 Wsub.2.1 Wsub.2.2
      Z.1 Z.2
  · have hm0 : 0 ≤ m := Wsub.2.2
    omega

end HodgeAtoms.Stack
