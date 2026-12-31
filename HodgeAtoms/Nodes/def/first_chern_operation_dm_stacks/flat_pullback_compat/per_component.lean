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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.cap_generator_component
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_pullback_tensor_power_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Per-component step of the left evaluation: for a component `Z` of the inverse
image, the generic-length multiple of the first Chern operation of `pL` on the
basis cycle of `Z` is `N⁻¹` times the weighted pushed normalized section divisor. -/
@[blueprint "first_chern_operation_dm_stacks_flat_pullback_per_component"]
theorem firstChernOperationDMStacks_flatPullback_perComponent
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
    (Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g Wsub.1 Z})
    (φZ : StackOver.Hom (Z.1.W.toStackOver X) (Wsub.1.W.toStackOver Y))
    (hcommZ : Nonempty
        (((show Z.1.W.toStack.toSchPseudofunctor ⟶ Wsub.1.W.toStack.toSchPseudofunctor from
            φZ.left) ≫
          (show Wsub.1.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver Y Wsub.1.W).left)) ≅
        ((show Z.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (ClosedSubstack.inclusionOver X Z.1.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left)))),
    let PZ := rationalSectionPullbackTarget φZ.left
      (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
      (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford LN
    ∀ (NZz : normalizationDatum X Z.1)
    (sZz : rationalSection Z.1.W.toStack PZ)
    (hsZz : sZz ≠ zeroRationalSection Z.1.W.toStack PZ)
    (coeffZ : ℚ)
    (hlenZ : HasFlatPullbackLength g Wsub.1 Z.1 coeffZ)
    (hdimZ : Z.1.dimension = WithBot.some (Int.toNat (m + (n : ℤ)) : ℕ∞))
    (h0Z : 0 ≤ m + (n : ℤ)),
    @firstChernOperationDMStacks K _ X hX pL hpL (m + (n : ℤ))
        (Finsupp.single ⟨Z.1, hdimZ, h0Z⟩
          (Classical.choose (inverse_image_length_exists hX hY g Wsub.1 Z.1 Z.2))) =
      ((N : ℚ))⁻¹ • (coeffZ •
        (rationalChowQuotientComparison X hX (m + (n : ℤ) - 1)).exists.choose
          (Submodule.Quotient.mk (cyclePushforward
            ⟨NZz.sourceWhole.isDeligneMumford, NZz.sourceWhole.isSeparated,
              NZz.sourceWhole.isFiniteType⟩ hX
            (show NZz.source.toOver ⟶ X.toOver from
              NZz.nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
            (normalization_pushforward_proper X Z.1 NZz)
            (m + (n : ℤ) - 1) (firstChernNormalizedDivisor X Z.1
              (wholeIntegralClosedSubstack X Z.1).isDeligneMumford PZ
              (isInvertible_rationalSectionPullbackTarget φZ.left
                (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
                (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford LN hLNInv)
              sZz hsZz NZz (m + (n : ℤ) - 1))))) := by
  intro pL hpL hWDM LW LN_pow LN hLNInv Z φZ hcommZ PZ NZz sZz hsZz coeffZ hlenZ hdimZ h0Z
  have hGenX : @firstChernOperationDMStacks K _ X hX pL hpL (m + (n : ℤ))
        (Finsupp.single ⟨Z.1, hdimZ, h0Z⟩
          (Classical.choose (inverse_image_length_exists hX hY g Wsub.1 Z.1 Z.2))) =
      Classical.choose (inverse_image_length_exists hX hY g Wsub.1 Z.1 Z.2) •
        @firstChernCapGenerator K _ X hX pL hpL Z.1 (m + (n : ℤ)) := by
    unfold firstChernOperationDMStacks
    rw [Finsupp.linearCombination_single]
  have hisoZ :=
    @restrictLineBundleToSubstack_pullback_tensorPower_iso X.X Y.X
      Z.1.W.toStack Wsub.1.W.toStack hX.1 hY.1
      (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
      (wholeIntegralClosedSubstack Y Wsub.1).isDeligneMumford g.left
      (ClosedSubstack.inclusionOver X Z.1.W).left
      (ClosedSubstack.inclusionOver Y Wsub.1.W).left φZ.left hcommZ L N
  have hcoeffZ : Classical.choose
        (inverse_image_length_exists hX hY g Wsub.1 Z.1 Z.2) = coeffZ :=
    inverse_image_length_unique g Wsub.1 Z.1
      (Classical.choose_spec (inverse_image_length_exists hX hY g Wsub.1 Z.1 Z.2))
      hlenZ
  rw [hGenX]
  have hcomp := @firstChernCapGenerator_flatPullback_component K _ X Y hX hY g pL hpL
    Wsub.1 Z.1 Z.2 φZ m n LN hLNInv sZz hsZz NZz N hN hisoZ
    coeffZ
  rw [hcoeffZ, hcomp, smul_comm]

end HodgeAtoms.Stack
