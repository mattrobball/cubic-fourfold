module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.exists_tensor_power_section_divisor_smul
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_pushforward_normalization_indep
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_eq_zero_of_dim_ne
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- **Independence of the rational section, tensor power, and normalization for
`firstChernCapGenerator`**: for every integer `m`, every `N ≥ 1`, every nonzero rational section
`s` of the transported `N`-fold tensor power of `L|_W`, and every normalization datum `a` of `W`,
`firstChernCapGenerator Y hY L W m` equals `N⁻¹` times the rational Chow class of the proper
pushforward along `i_W ∘ a.nu` of `firstChernNormalizedDivisor ... s hs a (m - 1)`. In particular,
any two choices of `(N, s, a)` yield the same element of `CH_{m-1}(Y)_ℚ` for every `m`. -/
@[blueprint "first_chern_cap_generator_eq_of_choice"]
theorem firstChernCapGenerator_eq_of_choice
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (W : IntegralClosedSubstack Y) (m : ℤ)
    (N : ℕ) (hN : 1 ≤ N)
    (s : rationalSection W.W.toStack
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
          (restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1
            (wholeIntegralClosedSubstack Y W).isDeligneMumford L) N).1))
    (hs : s ≠ zeroRationalSection W.W.toStack _)
    (a : normalizationDatum Y W) :
    let hW := wholeIntegralClosedSubstack Y W
    let hWDM := hW.isDeligneMumford
    let LW := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM L
    let hLWInv := isInvertible_restrictLineBundleToSubstack Y hY.1 L W
    let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N).1
    let LN : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj LN_pow
    let hLNInv := isInvertible_restrictScalars_of_isIso
      (structureSheafComparison W.W.toStack).inv LN_pow
      (hM := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N hN (hE := hLWInv))
    let divCycle := firstChernNormalizedDivisor Y W hWDM LN hLNInv s hs a (m - 1)
    let pushed := cyclePushforward
      ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
      hY
      (show a.source.toOver ⟶ Y.toOver from a.nu ≫ ClosedSubstack.inclusionOver Y W.W)
      (normalization_pushforward_proper Y W a)
      (m - 1)
      divCycle
    firstChernCapGenerator Y hY L W m =
      ((N : ℚ)⁻¹) • (rationalChowQuotientComparison Y hY (m - 1)).choose
        (Submodule.Quotient.mk pushed) := by
  unfold firstChernCapGenerator
  dsimp only
  let hW := wholeIntegralClosedSubstack Y W
  have hWDM : IsDeligneMumford W.W.toStack := hW.isDeligneMumford
  let LW := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM L
  have hLWInv := isInvertible_restrictLineBundleToSubstack Y hY.1 L W
  suffices hIndep : ∀ (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
      (s₁ : rationalSection W.W.toStack
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison W.W.toStack).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N₁).1))
      (hs₁ : s₁ ≠ zeroRationalSection W.W.toStack _)
      (s₂ : rationalSection W.W.toStack
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison W.W.toStack).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N₂).1))
      (hs₂ : s₂ ≠ zeroRationalSection W.W.toStack _)
      (a₁ a₂ : normalizationDatum Y W),
      let hLN₁Inv := isInvertible_restrictScalars_of_isIso
        (structureSheafComparison W.W.toStack).inv _
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N₁ hN₁ (hE := hLWInv))
      let hLN₂Inv := isInvertible_restrictScalars_of_isIso
        (structureSheafComparison W.W.toStack).inv _
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N₂ hN₂ (hE := hLWInv))
      ((N₁ : ℚ)⁻¹) • (rationalChowQuotientComparison Y hY (m - 1)).choose
        (Submodule.Quotient.mk
          (cyclePushforward
            ⟨a₁.sourceWhole.isDeligneMumford, a₁.sourceWhole.isSeparated,
              a₁.sourceWhole.isFiniteType⟩
            hY
            (show a₁.source.toOver ⟶ Y.toOver from a₁.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            (normalization_pushforward_proper Y W a₁)
            (m - 1)
            (firstChernNormalizedDivisor Y W hWDM _ hLN₁Inv s₁ hs₁ a₁ (m - 1)))) =
      ((N₂ : ℚ)⁻¹) • (rationalChowQuotientComparison Y hY (m - 1)).choose
        (Submodule.Quotient.mk
          (cyclePushforward
            ⟨a₂.sourceWhole.isDeligneMumford, a₂.sourceWhole.isSeparated,
              a₂.sourceWhole.isFiniteType⟩
            hY
            (show a₂.source.toOver ⟶ Y.toOver from a₂.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            (normalization_pushforward_proper Y W a₂)
            (m - 1)
            (firstChernNormalizedDivisor Y W hWDM _ hLN₂Inv s₂ hs₂ a₂ (m - 1)))) by
    have hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (W.W.toStackOver Y).X.toSchPseudofunctor.obj T), hW.W.objects.prop T x :=
      fun T x => by
        change (ClosedSubstack.top W.W.toStack).objects.prop T x
        rw [ClosedSubstack.top_objects_prop]
        trivial
    have hSec := @exists_tensorPower_nonzero_rationalSection _ (W.W.toStackOver Y) hW hall LW hLWInv
    have hN₀ : 1 ≤ Classical.choose hSec := Classical.choose (Classical.choose_spec hSec)
    let LN₀_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW (Classical.choose hSec)).1
    let LN₀ : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj LN₀_pow
    have hSec' : ∃ s : rationalSection W.W.toStack LN₀, s ≠ zeroRationalSection W.W.toStack LN₀ :=
      (congrArg
        (fun f =>
          let M := (SheafOfModules.restrictScalars.{u + 1} f).obj LN₀_pow
          ∃ s : rationalSection W.W.toStack M, s ≠ zeroRationalSection W.W.toStack M)
        (structureSheaf_to_ringCatSheaf_isIso W.W.toStack hWDM).2).mp
        (Classical.choose_spec (Classical.choose_spec hSec))
    exact hIndep (Classical.choose hSec) N hN₀ hN (Classical.choose hSec')
      (Classical.choose_spec hSec') s hs (Classical.choice (dmStackNormalization_exists K Y W)) a
  intro N₁ N₂ hN₁ hN₂ s₁ hs₁ s₂ hs₂ a₁ a₂
  dsimp only
  by_cases hm : 1 ≤ m
  · by_cases hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞)
    · rw [sectionDivisor_pushforward_normalization_indep Y hY W hWDM _ _ s₂ hs₂ a₂ a₁ (m - 1)]
      let M := N₁ * N₂
      have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      obtain ⟨t₁, ht₁, hdiv₁⟩ := exists_tensorPower_sectionDivisor_smul Y W hWDM
        a₁ LW hLWInv N₁ N₂ M hN₁ hN₂ rfl s₁ hs₁ (m - 1)
      obtain ⟨t₂, ht₂, hdiv₂⟩ := exists_tensorPower_sectionDivisor_smul Y W hWDM
        a₁ LW hLWInv N₂ N₁ M hN₂ hN₁ (Nat.mul_comm N₁ N₂) s₂ hs₂ (m - 1)
      have hW' : W.dimension =
          if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥ := by
        have hpos : 0 ≤ (m - 1) + 1 := by omega
        simp only [hpos, ↓reduceIte]
        simpa [sub_add_cancel] using hWdim
      let LM_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW M).1
      let LM : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison W.W.toStack).inv).obj LM_pow
      have hLMInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf W.W.toStack.toSchPseudofunctor) LM :=
        isInvertible_restrictScalars_of_isIso
          (structureSheafComparison W.W.toStack).inv LM_pow
          (hM := isInvertible_nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW M hM (hE := hLWInv))
      have hSub : ∃ f : (substackFunctionField Y W)ˣ,
          firstChernNormalizedDivisor Y W hWDM LM hLMInv t₁ ht₁ a₁ (m - 1) -
            firstChernNormalizedDivisor Y W hWDM LM hLMInv t₂ ht₂ a₁ (m - 1) =
            principalDivisor K Y (m - 1) W hW' a₁ f := by
        unfold firstChernNormalizedDivisor
        have hMInv := isInvertible_rationalSectionPullbackTarget
          (a₁.nu.left : StackInGroupoids.Hom a₁.source.X W.W.toStack)
          a₁.sourceWhole.isDeligneMumford hWDM LM hLMInv
        exact @sectionDivisor_sub_eq_principalDivisor K _ Y W m hm hW' a₁ _ hMInv _ _ _ _
      obtain ⟨f, hf⟩ := hSub
      let push := cyclePushforward
        ⟨a₁.sourceWhole.isDeligneMumford, a₁.sourceWhole.isSeparated, a₁.sourceWhole.isFiniteType⟩
        hY
        (show a₁.source.toOver ⟶ Y.toOver from a₁.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        (normalization_pushforward_proper Y W a₁)
        (m - 1)
      have hLN₁Inv := isInvertible_restrictScalars_of_isIso
        (structureSheafComparison W.W.toStack).inv _
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N₁ hN₁ (hE := hLWInv))
      have hLN₂Inv := isInvertible_restrictScalars_of_isIso
        (structureSheafComparison W.W.toStack).inv _
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N₂ hN₂ (hE := hLWInv))
      let d₁ := firstChernNormalizedDivisor Y W hWDM _ hLN₁Inv s₁ hs₁ a₁ (m - 1)
      let d₂ := firstChernNormalizedDivisor Y W hWDM _ hLN₂Inv s₂ hs₂ a₁ (m - 1)
      have hMemRat : (N₂ : ℚ) • push d₁ - (N₁ : ℚ) • push d₂ ∈
          rationalEquivalenceSubspace K Y hY (m - 1) := by
        have hPushSub : (N₂ : ℚ) • push d₁ - (N₁ : ℚ) • push d₂ =
            push (principalDivisor K Y (m - 1) W hW' a₁ f) := by
          rw [← map_smul, ← map_smul, ← map_sub]
          have h1 : firstChernNormalizedDivisor Y W hWDM LM hLMInv t₁ ht₁ a₁ (m - 1) =
              (N₂ : ℚ) • d₁ := hdiv₁
          have h2 : firstChernNormalizedDivisor Y W hWDM LM hLMInv t₂ ht₂ a₁ (m - 1) =
              (N₁ : ℚ) • d₂ := hdiv₂
          rw [← h1, ← h2, hf]
        rw [hPushSub, rationalEquivalenceSubspace_eq]
        exact Submodule.subset_span ⟨W, hW', a₁, f, rfl⟩
      have hQuotEq :
          (Submodule.Quotient.mk ((N₂ : ℚ) • push d₁) :
            rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 (m - 1) ⧸
              rationalEquivalenceSubspace K Y hY (m - 1)) =
          Submodule.Quotient.mk ((N₁ : ℚ) • push d₂) :=
        (Submodule.Quotient.eq _).2 hMemRat
      let e := (rationalChowQuotientComparison Y hY (m - 1)).choose
      have heEq : (N₂ : ℚ) • e (Submodule.Quotient.mk (push d₁)) =
          (N₁ : ℚ) • e (Submodule.Quotient.mk (push d₂)) := by
        have h1 := congrArg e hQuotEq
        simpa only [Submodule.Quotient.mk_smul, map_smul] using h1
      have hN1ne : (N₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN2ne : (N₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc
        (N₁ : ℚ)⁻¹ • e (Submodule.Quotient.mk (push d₁))
            = ((N₁ : ℚ)⁻¹ * (N₂ : ℚ)⁻¹) • ((N₂ : ℚ) • e (Submodule.Quotient.mk (push d₁))) := by
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ hN2ne, mul_one]
        _ = ((N₁ : ℚ)⁻¹ * (N₂ : ℚ)⁻¹) • ((N₁ : ℚ) • e (Submodule.Quotient.mk (push d₂))) := by
              rw [heEq]
        _ = (N₂ : ℚ)⁻¹ • e (Submodule.Quotient.mk (push d₂)) := by
              rw [smul_smul, mul_comm (N₁ : ℚ)⁻¹ (N₂ : ℚ)⁻¹, mul_assoc,
                inv_mul_cancel₀ hN1ne, mul_one]
    · have hZero : ∀ (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
          (hFInv : TauCeti.SheafOfModules.IsInvertible
            (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
          (s : rationalSection W.W.toStack F)
          (hs : s ≠ zeroRationalSection W.W.toStack F)
          (a : normalizationDatum Y W),
          firstChernNormalizedDivisor Y W hWDM F hFInv s hs a (m - 1) = 0 := by
        intro F hFInv s hs a
        unfold firstChernNormalizedDivisor
        ext D
        simp only [sectionDivisor, Finsupp.ofSupportFinite_coe, Finsupp.coe_zero, Pi.zero_apply]
        have hMInv := isInvertible_rationalSectionPullbackTarget
          (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
          a.sourceWhole.isDeligneMumford hWDM F hFInv
        exact Int.cast_eq_zero.mpr
          (@sectionOrder_eq_zero_of_dim_ne K _ Y W a _ hMInv _ _ m hm hWdim D.1 D.2.1)
      rw [hZero _ _ s₁ hs₁ a₁, hZero _ _ s₂ hs₂ a₂, map_zero, map_zero]
      simp only [Submodule.Quotient.mk_zero, map_zero, smul_zero]
  · have hZero : ∀ (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
        (hFInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
        (s : rationalSection W.W.toStack F)
        (hs : s ≠ zeroRationalSection W.W.toStack F)
        (a : normalizationDatum Y W),
        firstChernNormalizedDivisor Y W hWDM F hFInv s hs a (m - 1) = 0 := by
      intro F hFInv s hs a
      ext D
      exact False.elim (by have := D.2.2; omega)
    rw [hZero _ _ s₁ hs₁ a₁, hZero _ _ s₂ hs₂ a₂, map_zero, map_zero]
    simp only [Submodule.Quotient.mk_zero, map_zero, smul_zero]

end HodgeAtoms.Stack
