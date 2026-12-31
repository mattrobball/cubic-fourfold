module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.line_bundle_invertible
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.canonical_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_cap.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_normalized_image
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_pushforward_image
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_other_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_divisor_reduction
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Given compatibility of chart evaluation with zero schemes, intersecting the flat
pullback with the section divisor pushes forward the original fundamental class.
The section law is only required up to a 2-isomorphism. -/
theorem sectionCaseDivisor_of_chart_evaluation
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
    (W : IntegralClosedSubstack Y) (k : ℤ)
    (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k) :
    let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj
        (StackEffectiveCartierDivisor.lineBundle hX.1 D)
    letI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L :=
      isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv
        (StackEffectiveCartierDivisor.lineBundle hX.1 D)
        (hM := StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D)
    firstChernChowOperation X hX L (k + 1)
        (rationalChowFlatPullback hX hY q hq 1 hpure k
          (closedSubstackFundamentalChowClass Y hY W.W k)) =
      rationalChowReindex (X := X.X) (by omega : k = k + 1 - 1)
        (chowProperPushforward K k hY hX s
          (isProperMorphismDMStacks_of_isStackRegularClosedImmersion hY hX s 1 hs)
          (closedSubstackFundamentalChowClass Y hY W.W k)) := by
  classical
  let F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) :=
    StackEffectiveCartierDivisor.lineBundle hX.1 D
  have hFINV : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F :=
    StackEffectiveCartierDivisor.isInvertible_lineBundle hX.1 D
  let L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X.X).inv).obj F
  have : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison X.X).inv F
      (hM := hFINV)
  change firstChernChowOperation X hX L (k + ((1 : ℕ) : ℤ))
      (rationalChowFlatPullback hX hY q hq 1 hpure k
        (closedSubstackFundamentalChowClass Y hY W.W k)) =
    rationalChowReindex (X := X.X) (by omega : k = k + 1 - 1)
      (chowProperPushforward K k hY hX s
        (isProperMorphismDMStacks_of_isStackRegularClosedImmersion hY hX s 1 hs)
        (closedSubstackFundamentalChowClass Y hY W.W k))
  let τ := StackEffectiveCartierDivisor.canonicalSection hX.1 D
  let Z := locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ τ
  have hci := ((isStackRegularClosedImmersionOfCodimension_iff 1 s.left).mp hs).1
  have hproper := isProperMorphismDMStacks_of_isStackRegularClosedImmersion hY hX s 1 hs
  obtain ⟨V_s, r, hd, hr, ⟨e⟩, _, _, hchar, hpush⟩ :=
    section_case_pushforward_image hX hY q s ⟨Gamma⟩ hci hproper Z hD W k hW hk
  have hclass : chowProperPushforward K k hY hX s hproper
      (closedSubstackFundamentalChowClass Y hY W.W k) =
      closedSubstackFundamentalChowClass X hX V_s.W k := by
    rw [closedSubstackFundamentalChowClass_eq_quotient_single hY W k ⟨hW, hk⟩]
    unfold chowProperPushforward
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
    rw [hpush]
    exact (closedSubstackFundamentalChowClass_eq_quotient_single hX V_s k ⟨hd, hk⟩).symm
  rw [hclass]
  obtain ⟨V₀, hcomp, hlen, hcontains, huniq⟩ :=
    section_case_unique_component_length_one hX hY q hq hpure s Gamma hs W
  have hle : V_s.W ≤ V₀.W := by
    refine integralClosedSubstack_le_of_range_points_subset V_s V₀.W ?_
    rintro _ ⟨p, rfl⟩
    induction p using Quot.ind with
    | mk b =>
      obtain ⟨S, hS, x⟩ := b
      let G := (r.left.app ⟨op S⟩).toFunctor
      have : G.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mp hr S
      let w := G.objPreimage x
      let E := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op S⟩)).app w
      let E' := ((V_s.W.inclusionOver X).left.app ⟨op S⟩).toFunctor.mapIso
        (G.objObjPreimageIso x)
      have hx : V₀.W.objects.prop ⟨op S⟩ x.obj :=
        (V₀.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩).of_iso
          (E.symm ≪≫ E') (hcontains S hS w.obj w.property)
      exact ⟨Quot.mk _ ⟨S, hS, ⟨x.obj, hx⟩⟩, rfl⟩
  obtain ⟨a⟩ := dmStackNormalization_exists K X V₀
  obtain ⟨hpt, D₀, hdim, ⟨c, I, hne, hm, hI⟩, hu, hp⟩ :=
    section_case_normalized_image hX hY q hq hpure s Gamma hs F τ hD W k hW hk
      V_s hd hchar V₀ hcomp huniq hle r.left hr e a
  rw [firstChernChowOperation_flatPullback_integral hX hY q hq 1 hpure L W k hW hk]
  have : Finite {A : IntegralClosedSubstack X // IsInverseImageComponent q W A} :=
    inverse_image_components_finite hX hY q hq W
  let : Fintype {A : IntegralClosedSubstack X // IsInverseImageComponent q W A} :=
    Fintype.ofFinite _
  rw [Finset.sum_eq_single (⟨V₀, hcomp⟩ :
    {A : IntegralClosedSubstack X // IsInverseImageComponent q W A})]
  · have hcoeff : Classical.choose (inverse_image_length_exists hX hY q W V₀ hcomp) = 1 :=
      inverse_image_length_unique q W V₀
        (Classical.choose_spec (inverse_image_length_exists hX hY q W V₀ hcomp)) hlen
    rw [hcoeff, one_smul]
    exact section_case_chart_cap X hX F τ V₀ a k hk D₀ hdim hu hpt V_s hd hp
      (k + ((1 : ℕ) : ℤ)) (by omega) c I hne hm hI (heval V₀ a D₀ c)
  · intro A _ hA
    have hzero := section_case_firstChernCapGenerator_eq_zero_of_ne_uniqueComponent
      hX q s D hD W V₀ huniq A.1 A.2 (fun h => hA (Subtype.ext h)) (k + ((1 : ℕ) : ℤ))
    rw [hzero, smul_zero]
  · exact fun hn => absurd (Finset.mem_univ _) hn

end HodgeAtoms.Stack
