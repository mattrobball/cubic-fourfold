module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso.obstruction_point_class.picard_class.value.total.section_class.point_formula
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.point_test
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.quotient_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.flat_value.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.double_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.section_test

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.conormal_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap.api

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.abstract_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.conormal_comp
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.boundary_sum
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.double_cycle
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.cone_coefficient
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.dual_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.point_over
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.evaluated_section
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_coefficient
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.conormal_lift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_vector
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.iso_coefficient
public section

set_option autoImplicit false
set_option cleanup.letToHave false





open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage DerivedCategory.Q cochainDoubleFunctor instCategoryDerivedCategory
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

section

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E

set_option quotPrecheck false in
local notation "dual(" h ", " E ")" => (SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
  ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op E))

variable {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B) (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B)
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (a : SmoothAtlas B.toSchPseudofunctor) (A : RelativeDmCotangentPresentation p)


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- For one conormal frame and one point of the ordinary normal cone, identify the base of its
marked Picard image with the chart test object. Equality with the class of a marked section is
equivalent to fppf local liftability through the degree-zero differential of the negative frame
sum minus the section. -/
theorem chart_picardPointClass_iff_local_lift
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (φ : K ⟶ A.cotangentObject hX hB)
    (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
    (representativeMap : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, (A.cotangentObject hX hB)))
    (hrepr : IsChosenRepresentativeMap F hF hStk site hX _ Krep representativeMap)
    (normalComparison : chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
      (Pic(hX, (A.cotangentObject hX hB))).CoGrothendieck)
    (chart : RelativeConeEmbeddingChart p)
    (h : RealizesConeChartPicardComparison hB F hF hStk site p hX a A chartModel chart Krep representativeMap normalComparison)
    (picardMap : Pic(hX, (A.cotangentObject hX hB)) ⟶ Pic(hX, K))
    (hpic : IsDerivedDualPicardMap F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) K _ φ picardMap)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
    (b₀ : et(N₀) ≅ P.zero.dual) (b₁ : et(N₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map (stackFiniteLocallyFree_toEtaleMap δ) ≫
        b₁.hom = b₀.hom ≫ (MonoidalClosed.pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ)))
    {n : ℕ} (w : letI := chart.isClosedImmersion; Fin n → Γ(chart.i.conormal.obj, ⊤))
    (s : Fin n → N₁.carrier.val.obj (op chart.point))
    (hframe : IsConormalFrame hX hB A P.differential (P.iso.hom ≫ φ) N₁ b₁ chart w s)
    (iCone : letI := chart.isClosedImmersion
      Over.mk chart.i.normalConeToBase ⟶ ((relativeSpecSymmetricAlgebraAddGrp chart.U).obj
        (op (⟨(Scheme.Hom.conormal chart.i).obj, chartModel.conormalQC chart⟩ : QuasicoherentSheaf chart.U))).X)
    (hiCone : letI := chart.isClosedImmersion
      ∀ (T : Over chart.U) (z : T ⟶ Over.mk chart.i.normalConeToBase),
        let z' : T ⟶ (MorphismProperty.Over.forget _ _ chart.U).obj chart.i.normalConeOver := z
        relativeSpecSymmetricAlgebraPullbackHomEquiv _ T (z ≫ iCone) =
          ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
            (Scheme.Hom.conormal chart.i).obj (𝟙_ T.left.Modules)).symm
              (relativeSpecSymmetricAlgebraHomAddEquiv chart.i.conormal T
                (z' ≫ (MorphismProperty.Over.forget _ _ chart.U).map chart.i.normalConeToNormalSheafOver)))
    {T' : Scheme.{0}} (u : T' ⟶ chart.U)
    (ν : letI := chart.isClosedImmersion; Over.mk u ⟶ Over.mk chart.i.normalConeToBase)
    (hP : IsPicardStackOf dual(hX, K) Pic(hX, K))
    (O : (Pic(hX, K)).CoGrothendieck)
    (hO : letI := chart.isClosedImmersion
      O = (Pseudofunctor.CoGrothendieck.map picardMap).obj (normalComparison.obj ⟨T',
        ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection chart.toSource).app ⟨op T'⟩).toFunctor.obj
          (((chartModel.equivariant chart).φ.app ⟨op T'⟩).toFunctor.obj
            (((chartModel.atlas chart).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (ν.left ≫ iCone.left)))))⟩)) :
    letI := chart.isClosedImmersion
    ∃ κ : O.base ≅ (bC).obj (chart.pointAt u), ∀ (m : N₁.carrier.val.obj (op (chart.pointAt u)))
      (cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, K)).obj.obj (op O.base))
      (_ : IsDualSectionClass F hF hStk site hX P O.base cl (flatDualSection F hF hStk site hX c b₁ m κ.hom))
      (v : N₁.carrier.val.obj (op (chart.pointAt u)))
      (_ : v = -(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
                  (Xₛ).isGroupoid)).obj.obj (op (chart.pointAt u)) from normalConeSectionValue chart.i (Over.mk u) ν (w k)) •
                (show N₁.carrier.val.obj (op (chart.pointAt u)) from N₁.carrier.val.map (chart.pointAtHom u).op (s k))) - m),
      picardPointClass dual(hX, K) hP O = cl ↔
        ∃ R ∈ Scheme.fppfTopology T', ∀ ⦃T'' : Scheme.{0}⦄ (f : T'' ⟶ T'), R f →
          ∃ a : N₀.carrier.val.obj (op (restrictPoint (chart.pointAt u) f)),
            δ.val.app (op (restrictPoint (chart.pointAt u) f)) a =
              N₁.carrier.val.map (restrictPointMap (chart.pointAt u) f).op v := by
  let := chart.isClosedImmersion
  let : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  subst O
  have ha := h.abstractProjectedFrame
  extract_lets -descend -usedOnly -merge +onlyGivenNames X0 R0 O0 J0 v0 L0 forgetAb additiveK representativePic Z q sameScheme Oq Flq toFlat conormal at ha
  refine ha.elim fun H ha₀ => ha₀.elim fun dQC ha₁ => ha₁.elim fun dFlat hrest => ?_
  extract_lets -descend -usedOnly -merge +onlyGivenNames dualOn ad Qchart Pchart RU EtU at hrest
  refine hrest.elim fun rEt r => r.elim fun rFl r => ?_
  refine r.elim fun eEt r => r.elim fun eFl r => ?_
  refine r.elim fun vU r => r.elim fun square r => ?_
  refine r.elim fun restrictionEt r => r.elim fun restrictionFl r => ?_
  have hEt := r.1
  have hFl := r.2.1
  refine r.2.2.elim fun qEq r => r.elim fun lin r => ?_
  refine r.elim fun cmp r => r.elim fun geom r => ?_
  have hAtlas := r.1
  refine r.2.1.elim fun pm hpm => ?_
  refine r.2.2.1.elim fun N => ?_
  have transported := conormalChartSectionTest (G := geom.functor) representativeMap cmp dQC
    (chartModel.atlas chart) qEq hAtlas pm N (Over.mk u) (ν ≫ iCone)
  refine transported.elim fun L hL => ?_
  refine hL.elim fun N' hN => ?_
  refine hN.elim fun σ hσ => ?_
  refine hσ.elim fun hπ hρ => ?_
  refine hρ.elim fun ρ hρ' => ?_
  refine hρ'.2.elim fun g hp => ?_
  refine (normalSheafChartTests_pointAt F hF hStk site chart u _ g).elim fun κ hκ => ?_
  have hξ := isChartFlatDualPointIdentification.apply F site _ _ _ _ hpm.2 _ (g.hom ≫ ν ≫ iCone)
  refine ⟨(Over.forget _).mapIso κ, ?_⟩
  intro m cl hcl v hv
  refine Iff.trans ?_ (flatDualSection_double_frame_local_lift_iff F hF hStk site hX c hc δ P.differential
    b₀ b₁ hb ((Over.forget _).mapIso κ) m (structureSheafAsSmall_obj_eq F hF site (chart.pointAt u))
    (chart.pointAtHom u) (fun k => normalConeSectionValue chart.i (Over.mk u) ν (w k)) s v hv)
  have hfr := (isConormalFrame_iff hX hB A P.differential (P.iso.hom ≫ φ) N₁ b₁ chart w s).mp hframe
  refine hfr.elim fun M hfr0 => ?_
  refine hfr0.elim fun modelM hfr1 => ?_
  refine hfr1.elim fun I hfr2 => ?_
  refine hfr2.elim fun closed hfr3 => ?_
  refine hfr3.elim fun γ hfr4 => ?_
  refine hfr4.elim fun e hfr5 => ?_
  refine hfr5.elim fun pt hfr6 => ?_
  refine hfr6.elim fun ι hfr7 => ?_
  refine hfr7.elim fun π hfr8 => ?_
  refine hfr8.elim fun t hfr9 => ?_
  have hEnd := hfr9.1
  have hRep := hfr9.2.1
  let locEtU : HasDerivedCategory.{1} EtU :=
    letI := derivedSheafLocallySmall RU
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
  let d0 := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
  have top₀ := chartFrameCoefficient_normalCone F hF hStk site hX chart P.neg (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) d0 rEt rFl vU square eEt eFl
  set_option backward.isDefEq.respectTransparency true in
  · with_reducible_and_instances
      refine (r.2.2.2 M modelM I closed hEnd _ (P.iso.hom ≫ φ) _ _ rfl hRep).elim fun tr rest₁ => ?_
      refine rest₁.elim fun G' rest₂ => ?_
      refine rest₂.elim fun d' rest₃ => ?_
      refine rest₃.elim fun proj rest₄ => ?_
      refine rest₄.elim fun projEt hpr => ?_
      refine hpr.2.2.2.2.elim fun mEt hme => ?_
      refine hme.elim fun ordinary ho => ?_
      refine ho.elim fun b hbe => ?_
      refine hbe.elim fun f hf => ?_
    let smallFl := derivedSheafLocallySmall (ringCatSheaf Oq)
    let locFlU : HasDerivedCategory.{1} Flq :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso Flq (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard Flq))
    let pullU := Sheaf.modulePullback.{1} (R0.over Z.object) Oq vU
    have addU : pullU.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ vU).choose
    let overEt := SheafOfModules.overFunctor.{1} (ringCatSheaf R0) Z.object
    let overFl := SheafOfModules.overFunctor.{1} (ringCatSheaf O0) q
    have limEt := (sliceModuleRestriction_exact (ringCatSheaf R0) Z.object).1.1
    have colEt := (sliceModuleRestriction_exact (ringCatSheaf R0) Z.object).1.2
    have adEt : overEt.Additive := ⟨by intros; rfl⟩
    have limFl := (sliceModuleRestriction_exact (ringCatSheaf O0) q).1.1
    have colFl := (sliceModuleRestriction_exact (ringCatSheaf O0) q).1.2
    have adFl : overFl.Additive := ⟨by intros; rfl⟩
    have aEt := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ rEt).choose
    have aFl := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ rFl).choose
    have cy₁ := chartPicardClass_of_double F hF hStk site hX P φ Krep representativeMap hrepr picardMap hpic hP
      Z.object q rEt rFl vU square restrictionEt restrictionFl dFlat proj hpr.2.1
    with_reducible_and_instances
      have cy₃ := cy₁ projEt hpr.2.2.1 hpr.2.2.2.1 eEt eFl hEt hFl lin cmp tr hpr.1 f
    have cy₄a := cy₃ hf.2.2.2.1
    let z : (chartModel.quotient chart).X.toSchPseudofunctor.CoGrothendieck :=
        ⟨(Over.mk u).left, ((chartModel.atlas chart).app ⟨op (Over.mk u).left⟩).toFunctor.obj (ULift.up (Discrete.mk (ν ≫ iCone).left))⟩
    let grp := conormalTranslationGrpObjAdapter H
    let act := conormalTranslationAction dQC
    let pm0 := pm
    unfold conormalQuotientPointModel at pm0
    with_reducible_and_instances
      have cy₅ := @cy₄a _ rfl _ _ _ grp act _ _ _ _ _ _ pm0 _ _ _ L N' z ρ hρ'.1 σ hπ
    have cy₅a := cy₅ (g.hom ≫ ν ≫ iCone) hp
    have cy₆ := @cy₅a _ rfl cl _ hcl
    with_reducible_and_instances
      refine hf.1.elim fun mdl hmModel => ?_
    let E := doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
    with_reducible_and_instances
      have top₁ := top₀ sameScheme mdl hmModel.1
      refine (@top₁ M modelM mEt ordinary b γ _ E _ hmModel.2 hf.2.1 hf.2.2.1 hf.2.2.2.2).elim fun topPt htop => ?_
      let W : Over q := Over.mk (ρ ≫ (geom.functor.obj (L.obj z)).base.hom)
      refine (htop.2 W).elim fun absPt htest => ?_
      refine htest.elim fun test hpts => ?_
    let y := fun i => b₁.hom.val.app (op (normalSheafChartEtaleObject chart).object)
      (stackFiniteLocallyFree_toEtaleSection N₁ (op (normalSheafChartEtaleObject chart).object) (t i))
    have hvalues := hfr9.2.2.2.2
    have hsum := hvalues.1
    have hbase := hvalues.2.1
    have hdual := hvalues.2.2.1
    have ht := hvalues.2.2.2
    let trivialChart := ((schemeEtaleComparisonFunctor chart.U).obj (Scheme.Etale.mk (𝟙 chart.U))).object
    let opensSite := zariskiRestrictionSiteFunctor (schemeStack chart.U).toSchPseudofunctor chart.U trivialChart.v trivialChart.isEtale
    let Btop := (sliceChartFunctor hX Z.object).obj (opensSite.obj ⊤)
    have fr := transport_dual_frame_over Rₑ (normalSheafChartEtaleObject chart).object E ι π y hsum
      (by intro i k; nth_rw 1 [hbase k]; exact hdual i k) Btop
    with_reducible_and_instances
      have result := cy₆ _ _ fr.1 absPt test hpts.2.1 _ fr.2
    refine result.trans ?_
    have vector₀ := chartFrameDual_pointValue F hF hStk site hX c hc b₁ E chart
    have vector₁ := vector₀ W topPt htop.1 Btop absPt
    with_reducible_and_instances
      have vector₂ := vector₁ hpts.1
      have vector := fun i : Fin n => vector₂ (t i) (s i) (ht i) (((Over.forget q).mapIso κ).hom ≫ (bC).map (chart.pointAtHom u)) hκ.2
    refine local_boundary_sum_congr (ringCatSheaf R𝒻) _ _ (I := Fin n) _ _ _ _ _ ?_ ?_
    · exact vector
    intro k
    have eval₂ := hpts.2.2 (w k) _ κ.hom T' (chart.pointAt u).fiber.2
    have value := eval₂ u ν iCone (hiCone _ ν) g.hom hκ.1 _ hξ
      (structureSheafAsSmall_obj_eq F hF site (chart.pointAt u))
    with_reducible_and_instances
      have resultAt := value (ι k) (e k) pt hfr9.2.2.1 (hfr9.2.2.2.1 k) (hbase k)
    exact resultAt

end

end HodgeAtoms.Stack
