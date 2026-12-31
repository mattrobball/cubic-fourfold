module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_pullback_tensor_power_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.normalized_divisor_of_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.dominant_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_contracted_eq_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
import Mathlib.Order.SuccPred.Fin
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Projection formula for the first Chern operation on Deligne–Mumford stacks: for a proper
morphism `p : X ⟶ Y` and an invertible sheaf `L` on `Y`,
`c₁(L) ∩ p_* α = p_* (c₁(p^* L) ∩ α)` in `CH_{m-1}(Y)_ℚ`. -/
@[blueprint "first_chern_operation_dm_stacks_proper_pushforward_compat"]
theorem firstChernOperationDMStacks_cyclePushforward
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 m) :
    firstChernOperationDMStacks Y hY L m (cyclePushforward hX hY p hp m α) =
      chowProperPushforward K (m - 1) hX hY p hp
        (@firstChernOperationDMStacks K _ X hX
          (rationalSectionPullbackTarget p.left hX.1 hY.1 L)
          (isInvertible_rationalSectionPullbackTarget p.left hX.1 hY.1 L hL) m α) := by
  suffices hmain : ∀ (p' : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom X.X Y.X),
      p' = p.left →
      firstChernOperationDMStacks Y hY L m (cyclePushforward hX hY p hp m α) =
        chowProperPushforward K (m - 1) hX hY p hp
          (@firstChernOperationDMStacks K _ X hX
            (rationalSectionPullbackTarget p' hX.1 hY.1 L)
            (isInvertible_rationalSectionPullbackTarget p' hX.1 hY.1 L hL) m α) by
    exact hmain p.left rfl
  intro p' hp'
  let A : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 m →ₗ[ℚ]
      rationalChowGroup Y.X (m - 1) :=
    (firstChernOperationDMStacks Y hY L m).comp (cyclePushforward hX hY p hp m)
  let B : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 m →ₗ[ℚ]
      rationalChowGroup Y.X (m - 1) :=
    (chowProperPushforward K (m - 1) hX hY p hp).comp
      (@firstChernOperationDMStacks K _ X hX
        (rationalSectionPullbackTarget p' hX.1 hY.1 L)
        (isInvertible_rationalSectionPullbackTarget p' hX.1 hY.1 L hL) m)
  have hAB : A = B := by
    apply Finsupp.lhom_ext
    intro W q
    have h1 : A (Finsupp.single W 1) = B (Finsupp.single W 1) := by
      obtain ⟨V, factor, d, hfactor, hcomm, hdense, hCoarse, hEq, hZero⟩ :=
        cyclePushforward_single_spec hX hY p hp m W
      let iW : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom W.1.W.toStack X.X :=
        (ClosedSubstack.inclusionOver X W.1.W).left
      let iV : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom V.W.toStack Y.X :=
        (ClosedSubstack.inclusionOver Y V.W).left
      let pL := rationalSectionPullbackTarget p' hX.1 hY.1 L
      have hpL : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) pL :=
        isInvertible_rationalSectionPullbackTarget p' hX.1 hY.1 L hL
      let hW := wholeIntegralClosedSubstack X W.1
      let hWDM : IsDeligneMumford W.1.W.toStack := hW.isDeligneMumford
      let hV := wholeIntegralClosedSubstack Y V
      let hVDM : IsDeligneMumford V.W.toStack := hV.isDeligneMumford
      suffices hφ_main : ∀ (φ : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom W.1.W.toStack
          V.W.toStack), φ = factor.left → A (Finsupp.single W 1) = B (Finsupp.single W 1) by
        exact hφ_main factor.left rfl
      intro φ hφ
      -- Construct the induced continuous point-space map `fPts : |W| → |V|` and show it pulls back
      -- dense opens to dense subsets.
      let fPts : StackPoints W.1.W.toStack → StackPoints V.W.toStack :=
        Quot.map (fun a => ⟨a.S, a.isSpecOfField, (φ.app ⟨Opposite.op a.S⟩).toFunctor.obj a.x⟩) (by
          rintro a b ⟨S, hS, i, j, ⟨e⟩⟩
          refine ⟨S, hS, i, j, ⟨?_⟩⟩
          exact (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).symm.app a.x ≪≫
            (φ.app ⟨Opposite.op S⟩).toFunctor.mapIso e ≪≫
            (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app b.x)
      have hfPtsEq : ∀ (T : Scheme.{u})
          (t : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack T) W.1.W.toStack)
          (s : T),
          fPts (dmFiniteTypeProperStacks.pointOfScheme W.1.W.toStack T t s) =
            dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp t φ) s := by
        intro T t s
        refine Quot.sound ⟨Spec (T.residueField s),
          ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
            (.mk (Opposite.op (Spec (T.residueField s)))))).app _ ≪≫
          (Cat.Hom.toNatIso
            (φ.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
          (Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
            (.mk (Opposite.op (Spec (T.residueField s)))))).symm.app _
      have hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fPts := by
        change @Continuous _ _ (StackPoints.instTopologicalSpace W.1.W.toStack)
          (StackPoints.instTopologicalSpace V.W.toStack) fPts
        refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun q => ?_
        rw [continuous_coinduced_dom]
        have hfun : fPts ∘ StackPoints.ofScheme q =
            StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp q φ) :=
          funext (hfPtsEq U q)
        rw [hfun]
        exact continuous_iSup_rng (i := U)
          (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp q φ)
            continuous_coinduced_rng)
      have hPullDense : ∀ U : Set (dmFiniteTypeProperStacks.points V.W.toStack),
          @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) U →
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) U →
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack) (fPts ⁻¹' U) := by
        let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology V.W.toStack
        let : TopologicalSpace (dmFiniteTypeProperStacks.points W.1.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology W.1.W.toStack
        intro U hUOpen hUDense
        have hUNe : U.Nonempty :=
          @Dense.nonempty _ _ U V.irreducible.toNonempty hUDense
        have hRangeDense : Dense (Set.range fPts) :=
          hdense.mono (by
            rintro y ⟨a, rfl⟩
            refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, ?_⟩
            subst hφ
            rfl)
        obtain ⟨y, hyU, ⟨x, rfl⟩⟩ :=
          (dense_iff_inter_open.mp hRangeDense) U hUOpen hUNe
        have hPreOpen : IsOpen (fPts ⁻¹' U) := hfPts.isOpen_preimage U hUOpen
        exact @IsOpen.dense _ _ (fPts ⁻¹' U) W.1.irreducible.toPreirreducibleSpace hPreOpen ⟨x, hyU⟩
      -- Pick `N ≥ 1` and a nonzero rational section `sV` of `(L|_V)^{⊗N}` on `V`.
      have hallV : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : (V.W.toStackOver Y).X.toSchPseudofunctor.obj T), hV.W.objects.prop T x :=
        fun T x => by
          change (ClosedSubstack.top V.W.toStack).objects.prop T x
          rw [ClosedSubstack.top_objects_prop]
          trivial
      let LV := restrictLineBundleToSubstack iV hY.1 hVDM L
      have hLVInv := isInvertible_restrictLineBundleToSubstack Y hY.1 L V
      have hSecV := @exists_tensorPower_nonzero_rationalSection _ (V.W.toStackOver Y) hV hallV
        LV hLVInv
      let N : ℕ := Classical.choose hSecV
      have hN : 1 ≤ N := Classical.choose (Classical.choose_spec hSecV)
      let LN_V_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing V.W.toStack.toSchPseudofunctor) LV N).1
      let LN_V : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison V.W.toStack).inv).obj
          LN_V_pow
      have hSecV' : ∃ s : rationalSection V.W.toStack LN_V,
          s ≠ zeroRationalSection V.W.toStack LN_V :=
        (congrArg
          (fun f =>
            let M := (SheafOfModules.restrictScalars.{u + 1} f).obj LN_V_pow
            ∃ s : rationalSection V.W.toStack M, s ≠ zeroRationalSection V.W.toStack M)
          (structureSheaf_to_ringCatSheaf_isIso V.W.toStack hVDM).2).mp
          (Classical.choose_spec (Classical.choose_spec hSecV))
      obtain ⟨sV, hsV⟩ := hSecV'
      have hPowVInv := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing V.W.toStack.toSchPseudofunctor) LV N hN (hE := hLVInv)
      have hLN_VInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf V.W.toStack.toSchPseudofunctor) LN_V :=
        isInvertible_restrictScalars_of_isIso
          (structureSheafComparison V.W.toStack).inv LN_V_pow (hM := hPowVInv)
      -- Pull `sV` back along `factor` and transport along `factor^* LN_V ≅ LN_W`.
      let LW := restrictLineBundleToSubstack iW hX.1 hWDM pL
      have hLWInv := @isInvertible_restrictLineBundleToSubstack _ X hX.1 pL hpL W.1
      let LN_W_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing W.1.W.toStack.toSchPseudofunctor) LW N).1
      let LN_W : SheafOfModules.{u + 1} (structureSheaf W.1.W.toStack.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison W.1.W.toStack).inv).obj LN_W_pow
      have hPowWInv := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing W.1.W.toStack.toSchPseudofunctor) LW N hN (hE := hLWInv)
      have hLN_WInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf W.1.W.toStack.toSchPseudofunctor) LN_W :=
        isInvertible_restrictScalars_of_isIso
          (structureSheafComparison W.1.W.toStack).inv LN_W_pow (hM := hPowWInv)
      have hsPull := @dominant_rationalSectionPullback_ne_zero _ X Y W.1 V hWDM hVDM φ LN_V
        hLN_VInv fPts hfPts hfPtsEq hPullDense sV hsV
      have hcomm' := by
        open scoped Bicategory Pseudofunctor.StrongTrans in
        show Nonempty (((show W.1.W.toStack.toSchPseudofunctor ⟶
            V.W.toStack.toSchPseudofunctor from φ) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from iV)) ≅
          (show W.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from iW) ≫
            (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p'))
        rw [hφ, hp']
        exact hcomm
      have hiso : Nonempty (rationalSectionPullbackTarget φ hWDM hVDM LN_V ≅ LN_W) :=
        @restrictLineBundleToSubstack_pullback_tensorPower_iso X.X Y.X W.1.W.toStack V.W.toStack
          hX.1 hY.1 hWDM hVDM p' iW iV φ hcomm' L N
      have hPullInv := isInvertible_rationalSectionPullbackTarget φ hWDM hVDM LN_V hLN_VInv
      obtain ⟨sW, hsW, hdivEq⟩ := firstChernNormalizedDivisor_of_iso X W.1 hWDM
        (rationalSectionPullbackTarget φ hWDM hVDM LN_V) LN_W hPullInv hLN_WInv hiso _ hsPull
      obtain ⟨aW⟩ := IntegralSubstack.dmStackNormalization_exists K X W.1
      -- Rewrite the RHS using choice independence on `X`, the definition of `chowProperPushforward`,
      -- and isomorphism invariance of `firstChernNormalizedDivisor`.
      have hGenX : @firstChernOperationDMStacks K _ X hX pL hpL m (Finsupp.single W 1) =
          @firstChernCapGenerator K _ X hX pL hpL W.1 m := by
        unfold firstChernOperationDMStacks
        rw [Finsupp.linearCombination_single, one_smul]
      have hComparisonX := rationalChowQuotientComparison X hX (m - 1)
      have hComparisonX_choice : hComparisonX.choose = hComparisonX.exists.choose := by
        apply hComparisonX.unique
        · exact (hComparisonX.choose_eq_iff).mp rfl
        · exact hComparisonX.exists.choose_spec
      have hIndX := (@firstChernCapGenerator_eq_of_choice K _ X hX pL hpL W.1 m N hN sW hsW aW).symm
      rw [hComparisonX_choice] at hIndX
      have hRHS_eval : B (Finsupp.single W 1) =
          ((N : ℚ)⁻¹) • (rationalChowQuotientComparison Y hY (m - 1)).exists.choose
            (Submodule.Quotient.mk
              (cyclePushforward hX hY p hp (m - 1)
                (cyclePushforward
                  ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
                    aW.sourceWhole.isFiniteType⟩
                  hX
                  (show aW.source.toOver ⟶ X.toOver from
                    aW.nu ≫ ClosedSubstack.inclusionOver X W.1.W)
                  (normalization_pushforward_proper X W.1 aW)
                  (m - 1)
                  (firstChernNormalizedDivisor X W.1 hWDM _ hPullInv _ hsPull aW (m - 1))))) := by
        dsimp only [B, LinearMap.comp_apply]
        rw [hGenX, ← hIndX, map_smul]
        congr 1
        unfold chowProperPushforward
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
        exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (hdivEq aW (m - 1)))))
      by_cases hd : V.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m
      · obtain ⟨aV⟩ := IntegralSubstack.dmStackNormalization_exists K Y V
        have hGenY : firstChernOperationDMStacks Y hY L m
            (Finsupp.single ⟨V, hd⟩
              ((d : ℚ) * (IntegralSubstack.genericStabilizerOrder Y V : ℚ) /
                (IntegralSubstack.genericStabilizerOrder X W.1 : ℚ))) =
            ((d : ℚ) * (IntegralSubstack.genericStabilizerOrder Y V : ℚ) /
              (IntegralSubstack.genericStabilizerOrder X W.1 : ℚ)) •
              firstChernCapGenerator Y hY L V m := by
          unfold firstChernOperationDMStacks
          rw [Finsupp.linearCombination_single]
        have hComparisonY := rationalChowQuotientComparison Y hY (m - 1)
        have hComparisonY_choice : hComparisonY.choose = hComparisonY.exists.choose := by
          apply hComparisonY.unique
          · exact (hComparisonY.choose_eq_iff).mp rfl
          · exact hComparisonY.exists.choose_spec
        have hIndY := (firstChernCapGenerator_eq_of_choice Y hY L V m N hN sV hsV aV).symm
        rw [hComparisonY_choice] at hIndY
        have hGF := sectionDivisor_pullback_generically_finite hX hY p hp m W.1 W.2.1 W.2.2
          V hd.1 factor hfactor hcomm hdense d hCoarse LN_V hLN_VInv hWDM hVDM φ hφ
          fPts hfPts hfPtsEq hPullDense sV hsV hsPull aW aV
        dsimp only [A, LinearMap.comp_apply]
        rw [hEq hd, hGenY, ← hIndY, hRHS_eval, hGF]
        change _ = ((N : ℚ)⁻¹) • (rationalChowQuotientComparison Y hY (m - 1)).exists.choose
          (((d : ℚ) * (IntegralSubstack.genericStabilizerOrder Y V : ℚ) /
            (IntegralSubstack.genericStabilizerOrder X W.1 : ℚ)) • Submodule.Quotient.mk _)
        rw [map_smul, smul_comm]
        rfl
      · have hVne : V.dimension ≠ WithBot.some (Int.toNat m : ℕ∞) :=
          fun hVdim => hd ⟨hVdim, W.2.2⟩
        have hContract := sectionDivisor_pullback_contracted_eq_zero hX hY p hp m W.1 W.2.1 W.2.2
          V hVne factor hfactor hcomm hdense LN_V hLN_VInv hWDM hVDM φ hφ
          fPts hfPts hfPtsEq hPullDense sV hsV hsPull aW
        dsimp only [A, LinearMap.comp_apply]
        rw [hZero hd, map_zero, hRHS_eval, hContract]
        simp only [Submodule.Quotient.mk_zero, map_zero, smul_zero]
    have hq : Finsupp.single W q = q • Finsupp.single W (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, h1]
  exact congrArg (fun f => f α) hAB

end HodgeAtoms.Stack
