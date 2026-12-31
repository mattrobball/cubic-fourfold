module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity_normalized_divisor_commutativity
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_tensor_power_section_divisor_smul

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Commutativity of the first Chern cap generators: for invertible
`𝒪_Y`-modules `L` and `M` on a separated finite-type Deligne–Mumford stack `Y` over a field
`K`, an integer `m`, and an integral closed substack `W` of `Y`,
`c₁(L) ∩ c₁(M) ∩ [W] = c₁(M) ∩ c₁(L) ∩ [W]` in `CH_{m-2}(Y)_ℚ`, where the inner cap is
`firstChernCapGenerator`. -/
@[blueprint "commutativity_cap_generator"]
theorem firstChernCapGenerator_commutativity
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    ∀ (Y : StackOver B) (hY : IsSeparatedDMFiniteType Y)
      (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
      (m : ℤ) (W : IntegralClosedSubstack Y),
      firstChernChowOperation Y hY L (m - 1) (firstChernCapGenerator Y hY M W m) =
        firstChernChowOperation Y hY M (m - 1) (firstChernCapGenerator Y hY L W m) := by
  intro B Y hY L M hL hM m W
  let hW := wholeIntegralClosedSubstack Y W
  have hWDM : IsDeligneMumford W.W.toStack := hW.isDeligneMumford
  let LW := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM L
  let MW := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM M
  have hLWInv := isInvertible_restrictLineBundleToSubstack Y hY.1 L W
  have hMWInv := isInvertible_restrictLineBundleToSubstack Y hY.1 M W
  have hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (W.W.toStackOver Y).X.toSchPseudofunctor.obj T), hW.W.objects.prop T x :=
    fun T x => by
      change (ClosedSubstack.top W.W.toStack).objects.prop T x
      rw [ClosedSubstack.top_objects_prop]
      trivial
  have hSecL := @exists_tensorPower_nonzero_rationalSection _ (W.W.toStackOver Y) hW hall LW hLWInv
  have hNL : 1 ≤ Classical.choose hSecL := Classical.choose (Classical.choose_spec hSecL)
  let LN0_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW (Classical.choose hSecL)).1
  let LN0 : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).obj LN0_pow
  have hSecL' : ∃ s : rationalSection W.W.toStack LN0, s ≠ zeroRationalSection W.W.toStack LN0 :=
    (congrArg
      (fun f =>
        let M := (SheafOfModules.restrictScalars.{u + 1} f).obj LN0_pow
        ∃ s : rationalSection W.W.toStack M, s ≠ zeroRationalSection W.W.toStack M)
      (structureSheaf_to_ringCatSheaf_isIso W.W.toStack hWDM).2).mp
      (Classical.choose_spec (Classical.choose_spec hSecL))
  let sL := Classical.choose hSecL'
  have hsL : sL ≠ zeroRationalSection W.W.toStack LN0 := Classical.choose_spec hSecL'
  have hSecM := @exists_tensorPower_nonzero_rationalSection _ (W.W.toStackOver Y) hW hall MW hMWInv
  have hNM : 1 ≤ Classical.choose hSecM := Classical.choose (Classical.choose_spec hSecM)
  let MN0_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) MW (Classical.choose hSecM)).1
  let MN0 : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).obj MN0_pow
  have hSecM' : ∃ s : rationalSection W.W.toStack MN0, s ≠ zeroRationalSection W.W.toStack MN0 :=
    (congrArg
      (fun f =>
        let M := (SheafOfModules.restrictScalars.{u + 1} f).obj MN0_pow
        ∃ s : rationalSection W.W.toStack M, s ≠ zeroRationalSection W.W.toStack M)
      (structureSheaf_to_ringCatSheaf_isIso W.W.toStack hWDM).2).mp
      (Classical.choose_spec (Classical.choose_spec hSecM))
  let sM := Classical.choose hSecM'
  have hsM : sM ≠ zeroRationalSection W.W.toStack MN0 := Classical.choose_spec hSecM'
  let a : normalizationDatum Y W := Classical.choice (dmStackNormalization_exists K Y W)
  have hComparison : (rationalChowQuotientComparison Y hY (m - 1)).choose =
      (rationalChowQuotientComparison Y hY (m - 1)).exists.choose :=
    (rationalChowQuotientComparison Y hY (m - 1)).unique
      ((rationalChowQuotientComparison Y hY (m - 1)).choose_eq_iff.mp rfl)
      (rationalChowQuotientComparison Y hY (m - 1)).exists.choose_spec
  have hChow : ∀ (N : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) N]
      (w : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 (m - 1)),
      firstChernChowOperation Y hY N (m - 1)
          ((rationalChowQuotientComparison Y hY (m - 1)).exists.choose
            (Submodule.Quotient.mk w)) =
        firstChernOperationDMStacks Y hY N (m - 1) w := by
    intro N _ w
    unfold firstChernChowOperation
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
  have eM := firstChernCapGenerator_eq_of_choice Y hY M W m
    (Classical.choose hSecM) hNM sM hsM a
  have eL := firstChernCapGenerator_eq_of_choice Y hY L W m
    (Classical.choose hSecL) hNL sL hsL a
  rw [hComparison] at eM eL
  dsimp only at eM eL
  have hchild := firstChernNormalizedDivisor_commutativity Y hY L M W m
    (Classical.choose hSecL) hNL sL hsL (Classical.choose hSecM) hNM sM hsM a
  dsimp only at hchild
  rw [eM, eL, map_smul, map_smul, hChow, hChow,
    firstChernOperationDMStacks_cyclePushforward,
    firstChernOperationDMStacks_cyclePushforward]
  exact hchild

end HodgeAtoms.Stack
