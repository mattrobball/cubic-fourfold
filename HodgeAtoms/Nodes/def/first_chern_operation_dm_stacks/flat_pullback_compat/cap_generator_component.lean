module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.normalized_divisor_of_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Per-component value of the first Chern cap generator on `X`: for a component `Z`
of the inverse image of `W`, with `sZ` a nonzero rational section of the pullback of
`LN` along a morphism `Z ⟶ W` transported along the given isomorphism to
the `N`-fold tensor power of `pL|_Z`, multiplication by any rational scalar
`coeffZ` gives the same equality for the degree-`m + n` cap generator and
`N⁻¹` times the Chow class of the pushed-forward normalized section divisor. -/
@[blueprint "cap_generator_component"]
theorem firstChernCapGenerator_flatPullback_component
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y)
    (pL : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [hpL : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) pL]
    (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZcomp : IsInverseImageComponent g W Z)
    (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (m : ℤ) (n : ℕ) :
    let hZDM : IsDeligneMumford Z.W.toStack :=
      (wholeIntegralClosedSubstack X Z).isDeligneMumford
    let hWDM : IsDeligneMumford W.W.toStack :=
      (wholeIntegralClosedSubstack Y W).isDeligneMumford
    ∀ (LN : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
      (hLNInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf W.W.toStack.toSchPseudofunctor) LN),
      let PZ := rationalSectionPullbackTarget fZ.left hZDM hWDM LN
      ∀ (sZ : rationalSection Z.W.toStack PZ)
        (hsZ : sZ ≠ zeroRationalSection Z.W.toStack _)
        (NZ : normalizationDatum X Z)
        (N : ℕ) (hN : 1 ≤ N)
        (hiso : Nonempty (PZ ≅
          (SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison Z.W.toStack).inv).obj
            (TauCeti.SheafOfModules.nFoldSheafTensorPower
              (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)
              (restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X Z.W).left hX.1
                hZDM pL) N).1))
        (coeffZ : ℚ),
        coeffZ • firstChernCapGenerator X hX pL Z (m + (n : ℤ)) =
          coeffZ • (((N : ℚ))⁻¹ •
            (rationalChowQuotientComparison X hX (m + (n : ℤ) - 1)).exists.choose
              (Submodule.Quotient.mk (cyclePushforward
                ⟨NZ.sourceWhole.isDeligneMumford, NZ.sourceWhole.isSeparated,
                  NZ.sourceWhole.isFiniteType⟩ hX
                (show NZ.source.toOver ⟶ X.toOver from
                  NZ.nu ≫ ClosedSubstack.inclusionOver X Z.W)
                (normalization_pushforward_proper X Z NZ)
                (m + (n : ℤ) - 1) (firstChernNormalizedDivisor X Z hZDM PZ
                  (isInvertible_rationalSectionPullbackTarget fZ.left hZDM hWDM LN hLNInv)
                  sZ hsZ NZ (m + (n : ℤ) - 1))))) := by
  intro hZDM hWDM LN hLNInv PZ sZ hsZ NZ N hN hiso coeffZ
  have hPullInv := isInvertible_rationalSectionPullbackTarget fZ.left hZDM hWDM LN hLNInv
  have hLWInv := isInvertible_restrictLineBundleToSubstack X hX.1 pL Z
  have hPowInv := isInvertible_nFoldSheafTensorPower
    (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)
    (restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X Z.W).left hX.1 hZDM pL) N hN
    (hE := hLWInv)
  have hLN_ZInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Z.W.toStack.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Z.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing Z.W.toStack.toSchPseudofunctor)
          (restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X Z.W).left hX.1
            hZDM pL) N).1) :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison Z.W.toStack).inv _ (hM := hPowInv)
  obtain ⟨sZst, hsZst, hdivEq⟩ :=
    firstChernNormalizedDivisor_of_iso X Z hZDM PZ _ hPullInv hLN_ZInv hiso sZ hsZ
  have hComparisonX := rationalChowQuotientComparison X hX (m + (n : ℤ) - 1)
  have hComparisonX_choice : hComparisonX.choose = hComparisonX.exists.choose := by
    apply hComparisonX.unique
    · exact (hComparisonX.choose_eq_iff).mp rfl
    · exact hComparisonX.exists.choose_spec
  have hcap := @firstChernCapGenerator_eq_of_choice K _ X hX pL hpL Z (m + (n : ℤ)) N hN
    sZst hsZst NZ
  rw [hComparisonX_choice] at hcap
  dsimp only at hcap
  rw [hcap]
  exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _
    (hdivEq NZ (m + (n : ℤ) - 1))))))

end HodgeAtoms.Stack
