module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_twist
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Twisting the pullback by the Cartier line of a section adds the section pushforward. -/
theorem firstChern_section_twist_of_chart_evaluation
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1)
    (s : StackOver.Hom Y X)
    (Gamma : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (s.left.vcomp q.left) (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor))
    (hs : IsStackRegularClosedImmersionOfCodimension 1 s.left)
    (D : StackEffectiveCartierDivisor X.X hX.1)
    (hD : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D
      (locallyFreeSectionZeroSubstack hX.1
          (StackEffectiveCartierDivisor.lineBundle hX.1 D)
          ⟨inferInstance, inferInstance⟩
          (StackEffectiveCartierDivisor.canonicalSection hX.1 D)).objects.prop ⟨op T⟩ x ↔
        ∃ y : (StackOver.toOver Y).left.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (heval :
      let F := StackEffectiveCartierDivisor.lineBundle hX.1 D
      have _hFInv : TauCeti.SheafOfModules.IsInvertible
          (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D
      let s := StackEffectiveCartierDivisor.canonicalSection hX.1 D
      ∀ (V : IntegralClosedSubstack X) (a : normalizationDatum X V)
        (D₀ : IntegralClosedSubstack a.source) (c : sectionOrderChartEtale X V a D₀),
      let hV := wholeIntegralClosedSubstack X V
      let hVDM : IsDeligneMumford V.W.toStack := hV.isDeligneMumford
      let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
      have hLInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf X.X.toSchPseudofunctor) L :=
        isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv F
      let LV := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver X V.W).left hX.1 hVDM L
      let LN : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor) :=
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison V.W.toStack).inv).obj LV
      have _hLNInv : TauCeti.SheafOfModules.IsInvertible
          (R := structureSheaf V.W.toStack.toSchPseudofunctor) LN :=
        isInvertible_restrictScalars_of_isIso (structureSheafComparison V.W.toStack).inv LV
          (hM := @isInvertible_restrictLineBundleToSubstack _ X hX.1 L hLInv V)
      let σLN := restrictScalarsSection V.W.toStack LV (restrictSectionToSubstack X hX.1 F s V)
      let fPts := (points_map_continuous_existsUnique a.nu.left).choose
      let hfPts := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.1
      let hfPtsEq := (points_map_continuous_existsUnique a.nu.left).choose_spec.1.2
      let hPullDense := fun A hOpen hDense =>
        normalization_points_dense_preimage X V a fPts hfPts hfPtsEq A hOpen hDense
      let Mq := rationalSectionPullbackTarget a.nu.left a.sourceWhole.isDeligneMumford hVDM LN
      let r := rationalSectionRepresentative.pullback a.nu.left a.sourceWhole.isDeligneMumford
        hVDM LN fPts hfPts hfPtsEq hPullDense (rationalSectionRepresentativeOfHom LN σLN)
      (∀ (htop : r.denseOpen.val = Set.univ) (Lc : InvertibleSheaf c.U)
        (e : uliftModulePresheaf.{u + 1} _ Lc.obj.val ≅
          ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj Mq).val)
        (σ : Γ(Lc.obj, ⊤)),
        e.hom.app (op ⊤) (ULift.up σ) = r.sectionData.val
          (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp ⊤,
            fun _ _ _ => by rw [htop]; trivial⟩) →
        ∀ (S : Scheme.{u}) (f : S ⟶ c.U), Lc.zeroIdealSheaf σ ≤ f.ker ↔
          (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ s).objects.prop
            ⟨op S⟩ ((((c.p.vcomp a.nu.left).vcomp (V.W.inclusionOver X).left).app
              ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)))
    (hproper : IsProperMorphismDMStacks hY hX s)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (M : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) M]
    (e : let toComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).hom
         let fromComm := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv
         let P := rationalSectionPullbackTarget q.left hX.1 hY.1 L
         let N := fromComm.obj (StackEffectiveCartierDivisor.lineBundle hX.1 D)
         M ≅ fromComm.obj (TauCeti.SheafOfModules.tensorProduct
           (structureSheafCommRing X.X.toSchPseudofunctor) (toComm.obj P) (toComm.obj N)))
    (k : ℤ)
    (α : rationalChowGroup Y.X k) :
    cast (congrArg (rationalChowGroup X.X) (by omega : k + 1 - 1 = k))
        (firstChernChowOperation X hX M (k + 1)
          (rationalChowFlatPullback hX hY q hq 1 hpure k α)) =
      cast (congrArg (rationalChowGroup X.X) (by omega : k - 1 + 1 = k))
        (rationalChowFlatPullback hX hY q hq 1 hpure (k - 1)
          (firstChernChowOperation Y hY L k α)) +
      chowProperPushforward K k hY hX s hproper α := by
  let N := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj
    (StackEffectiveCartierDivisor.lineBundle hX.1 D)
  have hN := isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv
    (StackEffectiveCartierDivisor.lineBundle hX.1 D)
    (hM := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D)
  refine firstChern_section_twist_of_integral hX hY q hq hpure s hproper L M N e k ?_ α
  intro W hw hk
  exact sectionCaseDivisor_of_chart_evaluation hX hY q hq hpure s Gamma hs D hD
    heval W k hw hk

end HodgeAtoms.Stack
