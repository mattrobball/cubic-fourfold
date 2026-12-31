module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity_normalized_divisor_additivity
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_tensor_power_section_divisor_smul
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Additivity of the first Chern cap generator in the line bundle: for invertible
`𝒪_Y`-modules `L` and `M` on a separated finite-type Deligne–Mumford stack `Y` over a field
`K`, a nonnegative integer `m`, and an integral closed substack `W` of `Y` of dimension `m`,
`c₁(L ⊗ M) ∩ [W] = c₁(L) ∩ [W] + c₁(M) ∩ [W]`
in `CH_{m-1}(Y)_ℚ`, where `L ⊗ M` is the tensor product on the étale ringed site
transported back to `𝒪_Y`-modules. -/
@[blueprint "tensor_additivity_generator_additivity"]
theorem firstChernCapGenerator_tensor_additivity
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    ∀ (Y : StackOver B) (hY : Good Y)
      (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
      [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
      [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
      (m : ℤ) (W : IntegralClosedSubstack Y)
      (_hWm : W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m),
      (let toCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
       let fromCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
       let LM := fromCommY.obj (TauCeti.SheafOfModules.tensorProduct
         (structureSheafCommRing Y.X.toSchPseudofunctor) (toCommY.obj L) (toCommY.obj M))
       haveI : TauCeti.SheafOfModules.IsInvertible
           (R := TauCeti.SheafOfModules.ringCatSheaf
             (structureSheafCommRing Y.X.toSchPseudofunctor))
           (toCommY.obj L) :=
         isInvertible_restrictScalars_of_isIso
           (structureSheafComparison Y.X).hom L (hM := hL)
       haveI : TauCeti.SheafOfModules.IsInvertible
           (R := TauCeti.SheafOfModules.ringCatSheaf
             (structureSheafCommRing Y.X.toSchPseudofunctor))
           (toCommY.obj M) :=
         isInvertible_restrictScalars_of_isIso
           (structureSheafComparison Y.X).hom M (hM := hM)
       haveI : TauCeti.SheafOfModules.IsInvertible
           (R := structureSheaf Y.X.toSchPseudofunctor) LM :=
         isInvertible_restrictScalars_of_isIso
           (structureSheafComparison Y.X).inv _
           (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
             (R := structureSheafCommRing Y.X.toSchPseudofunctor)
             (M := toCommY.obj L) (N := toCommY.obj M))
       firstChernCapGenerator Y hY LM W m = firstChernCapGenerator Y hY L W m + firstChernCapGenerator Y hY M W m) := by
  intro B Good Y hY L M hL hM m W _hWm toCommY fromCommY LM
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.X.toSchPseudofunctor))
      (toCommY.obj L) :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison Y.X).hom L (hM := hL)
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.X.toSchPseudofunctor))
      (toCommY.obj M) :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison Y.X).hom M (hM := hM)
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) LM :=
    isInvertible_restrictScalars_of_isIso
      (structureSheafComparison Y.X).inv _
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
        (R := structureSheafCommRing Y.X.toSchPseudofunctor)
        (M := toCommY.obj L) (N := toCommY.obj M))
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
  let sL0 := Classical.choose hSecL'
  have hsL0 : sL0 ≠ zeroRationalSection W.W.toStack LN0 := Classical.choose_spec hSecL'
  let sM0 := Classical.choose hSecM'
  have hsM0 : sM0 ≠ zeroRationalSection W.W.toStack MN0 := Classical.choose_spec hSecM'
  let a : normalizationDatum Y W := Classical.choice (dmStackNormalization_exists K Y W)
  have hNtot : 1 ≤ Classical.choose hSecL * Classical.choose hSecM :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨tL, htL, _hdivL⟩ := exists_tensorPower_sectionDivisor_smul Y W hWDM
    a LW hLWInv (Classical.choose hSecL) (Classical.choose hSecM)
    (Classical.choose hSecL * Classical.choose hSecM) hNL (by omega) rfl sL0 hsL0 (m - 1)
  obtain ⟨tM, htM, _hdivM⟩ := exists_tensorPower_sectionDivisor_smul Y W hWDM
    a MW hMWInv (Classical.choose hSecM) (Classical.choose hSecL)
    (Classical.choose hSecL * Classical.choose hSecM) hNM (by omega)
    (Nat.mul_comm _ _) sM0 hsM0 (m - 1)
  obtain ⟨u, hu, hdiv⟩ := firstChernNormalizedDivisor_tensor_additivity Y hY L M W (m - 1)
    (Classical.choose hSecL * Classical.choose hSecM) hNtot tL htL tM htM a
  have eL := firstChernCapGenerator_eq_of_choice Y hY L W m
    (Classical.choose hSecL * Classical.choose hSecM) hNtot tL htL a
  have eM := firstChernCapGenerator_eq_of_choice Y hY M W m
    (Classical.choose hSecL * Classical.choose hSecM) hNtot tM htM a
  have eLM := firstChernCapGenerator_eq_of_choice Y hY LM W m
    (Classical.choose hSecL * Classical.choose hSecM) hNtot u hu a
  dsimp only at hdiv eL eM eLM
  rw [eLM, eL, eM]
  simp only [← smul_add, ← map_add, ← Submodule.Quotient.mk_add]
  apply congrArg
  apply congrArg
  apply congrArg
  apply congrArg
  exact hdiv

end HodgeAtoms.Stack
