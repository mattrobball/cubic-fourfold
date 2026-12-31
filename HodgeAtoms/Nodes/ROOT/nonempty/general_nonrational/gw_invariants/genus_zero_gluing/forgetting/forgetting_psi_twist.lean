module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.chart_section_twist
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.one
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing rationalSectionRepresentative.pullback

/-- The cotangent comparison for one marking from a Cartier twist and the
zero-scheme comparison on normalization charts. -/
theorem forgettingPsi_of_cartier_twist
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (i : Fin n) (s : ForgettingMarkedSection Y n β hStable i) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
    (flat : IsFlatMorphismDMStacks q.left) (pure : IsPureRelativeDimensionDMStacks q.left 1)
    (hs : IsProperMorphismDMStacks hM hM' s.hom)
    (_hreg : IsStackRegularClosedImmersionOfCodimension 1 s.hom.left)
    (D : StackEffectiveCartierDivisor M'.X hM'.1)
    (_hD : ∀ (T : Scheme.{0}) (x : M'.X.toSchPseudofunctor.obj ⟨op T⟩),
      letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hM'.1 D
      (locallyFreeSectionZeroSubstack hM'.1
          (StackEffectiveCartierDivisor.lineBundle hM'.1 D)
          ⟨inferInstance, inferInstance⟩
          (StackEffectiveCartierDivisor.canonicalSection hM'.1 D)).objects.prop ⟨op T⟩ x ↔
        ∃ y : (StackOver.toOver M).left.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.hom.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (_heval :
      let F := StackEffectiveCartierDivisor.lineBundle hM'.1 D
      have _hFInv : TauCeti.SheafOfModules.IsInvertible
          (R := ringCatSheaf (structureSheafCommRing M'.X.toSchPseudofunctor)) F := StackEffectiveCartierDivisor.isInvertible_lineBundle hM'.1 D
      let s := StackEffectiveCartierDivisor.canonicalSection hM'.1 D
      ∀ (V : IntegralClosedSubstack M') (a : normalizationDatum M' V)
        (D₀ : IntegralClosedSubstack a.source) (c : sectionOrderChartEtale M' V a D₀),
      let hV := wholeIntegralClosedSubstack M' V
      let hVDM : IsDeligneMumford V.W.toStack := hV.isDeligneMumford
      let L : SheafOfModules.{1} (structureSheaf M'.X.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{1} (structureSheafComparison M'.X).inv).obj F
      have hLInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf M'.X.toSchPseudofunctor) L :=
        isInvertible_restrictScalars_of_isIso (structureSheafComparison M'.X).inv F
      let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver M' V.W).left hM'.1 hVDM L
      let LN : SheafOfModules.{1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{1} (structureSheafComparison V.W.toStack).inv).obj LV
      have _hLNInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf V.W.toStack.toSchPseudofunctor) LN :=
        isInvertible_restrictScalars_of_isIso (structureSheafComparison V.W.toStack).inv LV
          (hM := @isInvertible_restrictLineBundleToSubstack _ M' hM'.1 L hLInv V)
      let σLN := restrictScalarsSection V.W.toStack LV (restrictSectionToSubstack M' hM'.1 F s V)
      let fPts := (points_map_continuous_existsUnique a.nu.left).choose
      let hfPts := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.1
      let hfPtsEq := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.2
      let hPullDense := fun A hOpen hDense =>
        normalization_points_dense_preimage M' V a fPts hfPts hfPtsEq A hOpen hDense
      let Mq := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
      let r := rationalSectionRepresentative.pullback a.nu.left a.sourceWhole.isDeligneMumford
        hVDM LN fPts hfPts hfPtsEq hPullDense (rationalSectionRepresentativeOfHom LN σLN)
      (∀ (htop : r.denseOpen.val = Set.univ) (Lc : InvertibleSheaf c.U)
        (e : uliftModulePresheaf.{1} _ Lc.obj.val ≅
          ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj Mq).val)
        (σ : Γ(Lc.obj, ⊤)),
        e.hom.app (op ⊤) (ULift.up σ) = r.sectionData.val
          (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp ⊤,
            fun _ _ _ => by rw [htop]; trivial⟩) →
        ∀ (S : Scheme.{0}) (f : S ⟶ c.U), Lc.zeroIdealSheaf σ ≤ f.ker ↔
          (locallyFreeSectionZeroSubstack hM'.1 F ⟨inferInstance, inferInstance⟩ s).objects.prop
            ⟨op S⟩ ((((c.p.vcomp a.nu.left).vcomp (V.W.inclusionOver M').left).app
              ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)))
    (_e :
      let toComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison M'.X).hom
      let fromComm := SheafOfModules.restrictScalars.{1} (structureSheafComparison M'.X).inv
      let L := stableMapPsiPowerCotangentModule Y n β hM.1
        (chosenStableMapMarkedCotangentPresentation Y n β hM.1) i
      let P := rationalSectionPullbackTarget q.left hM'.1 hM.1 L
      let N := fromComm.obj (StackEffectiveCartierDivisor.lineBundle hM'.1 D)
      stableMapPsiPowerCotangentModule Y (n + 1) β hM'.1
          (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1) i.succ ≅
        fromComm.obj (TauCeti.SheafOfModules.tensorProduct
          (structureSheafCommRing M'.X.toSchPseudofunctor) (toComm.obj P) (toComm.obj N)))
    (k : ℤ) (α : rationalChowGroup M.X k),
      let toK : ∀ j : ℤ, j = k → rationalChowGroup M'.X j → rationalChowGroup M'.X k :=
        fun j h x => cast (congrArg (fun j' : ℤ => rationalChowGroup M'.X j') h) x
      toK _ (Int.add_sub_cancel k 1)
          (stableMapPsiPower Y (n + 1) β i.succ 1 (k + ((1 : ℕ) : ℤ))
            (rationalChowFlatPullback hM' hM q flat 1 pure k α)) =
        toK _ (Int.sub_add_cancel k 1)
          (rationalChowFlatPullback hM' hM q flat 1 pure (k - ((1 : ℕ) : ℤ))
            (stableMapPsiPower Y n β i 1 k α)) +
        chowProperPushforward ℂ k hM hM' s.hom hs α := by
  intro M M' q hM hM' flat pure hs hreg D hD heval e k α toK
  obtain ⟨γ⟩ := forgettingSection_retraction_iso Y n β hStable i s
  let L := stableMapPsiPowerCotangentModule Y n β hM.1
    (chosenStableMapMarkedCotangentPresentation Y n β hM.1) i
  let L' := stableMapPsiPowerCotangentModule Y (n + 1) β hM'.1
    (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1) i.succ
  have twisted := @firstChern_section_twist_of_chart_evaluation ℂ _
    (stableMapDMRealization Y (n + 1) β) (stableMapDMRealization Y n β) hM' hM
    (actualStabilizationStableRange Y n β hStable).2.val.2.1 flat pure
    s.hom γ hreg D hD heval hs L (stableMapPsiPowerCotangentModule_isInvertible Y n β hM.1
      (chosenStableMapMarkedCotangentPresentation Y n β hM.1) i)
    L' (stableMapPsiPowerCotangentModule_isInvertible Y (n + 1) β hM'.1
      (chosenStableMapMarkedCotangentPresentation Y (n + 1) β hM'.1) i.succ) e k α
  have one (Z : StackOver (Spec (CommRingCat.of ℂ))) (hZ : IsSeparatedDMFiniteType Z)
      (A : SheafOfModules.{1} (structureSheaf Z.X.toSchPseudofunctor))
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) A]
      (j : ℤ) (x : rationalChowGroup Z.X j) :
      firstChernChowOperationIter Z hZ A 1 j x = firstChernChowOperation Z hZ A j x := by
    have hj : j = j - ((0 : ℕ) : ℤ) := (Int.sub_zero j).symm
    rw [firstChernChowOperationIter_one, ← rationalChowReindex_apply (X := Z.X) hj x,
      firstChernChowOperation_reindex Z hZ A hj (congrArg (fun l => l - 1) hj) x,
      rationalChowReindex_apply, cast_cast, cast_eq]
  rw [stableMapPsiPower_eq.{0, 0} Y (n + 1) β hM'.1, stableMapPsiPower_eq.{0, 0} Y n β hM.1,
    one (stableMapDMRealization Y (n + 1) β) hM' L', one (stableMapDMRealization Y n β) hM L]
  exact twisted

end HodgeAtoms.Stack
