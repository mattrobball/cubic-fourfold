module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_n_fold_tensor_power
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.nfold_tensor_power_mul_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalized_divisor_tensor_power_smul

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For an invertible sheaf `E` on `structureSheafCommRing W`, a normalization `a` of `W`,
positive integers `N` and `k` with `M = N * k`, and a nonzero rational section `s` of the
transported `N`-fold tensor power of `E`, there exists a nonzero rational section `t` of the
transported `M`-fold tensor power of `E` whose degree-`d` section divisor
`firstChernNormalizedDivisor` on `a.source` equals `k` times that of `s`. -/
@[blueprint "exists_tensor_power_section_divisor_smul"]
theorem exists_tensorPower_sectionDivisor_smul
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (a : normalizationDatum Y W)
    (E : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor)))
    (hEInv : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing W.W.toStack.toSchPseudofunctor)) E)
    (N k M : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) (hM : M = N * k)
    (s : rationalSection W.W.toStack
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N).1))
    (hs : s ≠ zeroRationalSection W.W.toStack _)
    (d : ℤ) :
    let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N).1
    let LN : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj LN_pow
    have hLNInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf W.W.toStack.toSchPseudofunctor) LN :=
      isInvertible_restrictScalars_of_isIso
        (structureSheafComparison W.W.toStack).inv LN_pow
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N hN (hE := hEInv))
    let LM_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E M).1
    let LM : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj LM_pow
    have hLMInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf W.W.toStack.toSchPseudofunctor) LM :=
      isInvertible_restrictScalars_of_isIso
        (structureSheafComparison W.W.toStack).inv LM_pow
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E M
          (by rw [hM]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
          (hE := hEInv))
    ∃ (t : rationalSection W.W.toStack LM)
      (ht : t ≠ zeroRationalSection W.W.toStack LM),
      firstChernNormalizedDivisor Y W hWDM LM hLMInv t ht a d =
        (k : ℚ) • firstChernNormalizedDivisor Y W hWDM LN hLNInv s hs a d := by
  dsimp only
  obtain ⟨ψ⟩ := nFoldSheafTensorPower_mul_iso_restrict Y W hWDM E hEInv N k M hN hk hM
  have hLNInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N).1) :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison W.W.toStack).inv _
      (hM := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing W.W.toStack.toSchPseudofunctor) E N hN (hE := hEInv))
  refine ⟨rationalSectionMapIso ψ (tensorPowerRationalSection _ k s),
    rationalSectionMapIso_ne_zero ψ _
      (tensorPowerRationalSection_ne_zero (wholeIntegralClosedSubstack Y W)
        (ClosedSubstack.top_objects_prop W.W.toStack) _ hLNInv k hk s hs), ?_⟩
  exact firstChernNormalizedDivisor_tensorPower_smul Y W hWDM a E hEInv N k M hN hk hM
    s hs d ψ _
