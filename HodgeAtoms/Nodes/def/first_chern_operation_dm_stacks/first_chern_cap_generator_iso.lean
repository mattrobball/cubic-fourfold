module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.normalized_divisor_of_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.nfold_congr_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- First Chern cap generators depend only on the isomorphism class of the invertible sheaf. -/
@[blueprint "first_chern_cap_generator_iso"]
theorem firstChernCapGenerator_iso
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M N : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) M]
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) N]
    (e : M ≅ N) (W : IntegralClosedSubstack Y) (m : ℤ) :
    firstChernCapGenerator Y hY M W m = firstChernCapGenerator Y hY N W m := by
  have hWDM : IsDeligneMumford W.W.toStack :=
    (wholeIntegralClosedSubstack Y W).isDeligneMumford
  let LW_M := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM M
  let LW_N := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM N
  have hLW_M := isInvertible_restrictLineBundleToSubstack Y hY.1 M W
  have hLW_N := isInvertible_restrictLineBundleToSubstack Y hY.1 N W
  have hiso_LW : LW_M ≅ LW_N :=
    (HodgeAtoms.dmModulePullback (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM).mapIso
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Y.X).hom).mapIso e)
  have hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (W.W.toStackOver Y).X.toSchPseudofunctor.obj T),
      (wholeIntegralClosedSubstack Y W).W.objects.prop T x :=
    fun T x => by
      change (ClosedSubstack.top W.W.toStack).objects.prop T x
      rw [ClosedSubstack.top_objects_prop]
      trivial
  have hSec := @exists_tensorPower_nonzero_rationalSection _ (W.W.toStackOver Y)
    (wholeIntegralClosedSubstack Y W) hall LW_M hLW_M
  have ht0 : 1 ≤ Classical.choose hSec := Classical.choose (Classical.choose_spec hSec)
  set t : ℕ := Classical.choose hSec with ht_def
  have ht : 1 ≤ t := ht0
  let LN_M_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW_M t).1
  let LN_N_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW_N t).1
  let LN_M : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).obj LN_M_pow
  let LN_N : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).obj LN_N_pow
  have hSec' : ∃ s : rationalSection W.W.toStack LN_M, s ≠ zeroRationalSection W.W.toStack LN_M :=
    (congrArg
      (fun f =>
        let M' := (SheafOfModules.restrictScalars.{u + 1} f).obj LN_M_pow
        ∃ s : rationalSection W.W.toStack M', s ≠ zeroRationalSection W.W.toStack M')
      (structureSheaf_to_ringCatSheaf_isIso W.W.toStack hWDM).2).mp
      (Classical.choose_spec (Classical.choose_spec hSec))
  let s_M : rationalSection W.W.toStack LN_M := Classical.choose hSec'
  have hs_M : s_M ≠ zeroRationalSection W.W.toStack LN_M := Classical.choose_spec hSec'
  have hLN_M_pow_inv := isInvertible_nFoldSheafTensorPower
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW_M t ht (hE := hLW_M)
  have hLN_N_pow_inv := isInvertible_nFoldSheafTensorPower
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW_N t ht (hE := hLW_N)
  have hLN_M : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) LN_M :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison W.W.toStack).inv LN_M_pow (hM := hLN_M_pow_inv)
  have hLN_N : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) LN_N :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison W.W.toStack).inv LN_N_pow (hM := hLN_N_pow_inv)
  obtain ⟨iso_pow⟩ := nFoldSheafTensorPower_congr
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW_M LW_N hiso_LW t
  have hiso_LN : LN_M ≅ LN_N :=
    (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).mapIso iso_pow
  obtain ⟨s_N, hs_N, hdiv⟩ := firstChernNormalizedDivisor_of_iso Y W hWDM LN_M LN_N
    hLN_M hLN_N ⟨hiso_LN⟩ s_M hs_M
  obtain ⟨a0⟩ := dmStackNormalization_exists K Y W
  have hM_eq := firstChernCapGenerator_eq_of_choice Y hY M W m t ht s_M hs_M a0
  have hN_eq := firstChernCapGenerator_eq_of_choice Y hY N W m t ht s_N hs_N a0
  dsimp only at hM_eq hN_eq
  rw [hM_eq, hN_eq]
  congr 2
  congr 1
  congr 1
  exact (hdiv a0 (m - 1)).symm

end HodgeAtoms.Stack
