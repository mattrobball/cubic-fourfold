module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.coneChartQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.existsMatchingMap_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChart_points_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChart_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChart_points_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChart_normalizedMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/-- Two maps of quasi-coherent sheaves with equal ends and the same underlying map of
modules are equal. -/
theorem quasicoherentHom_heq {U : Scheme.{0}} {I I' V V' : QuasicoherentSheaf U}
    {f : I.obj ⟶ V.obj} {f' : I'.obj ⟶ V'.obj} (hI : I = I') (hV : V = V') (hf : HEq f f') :
    HEq (⟨f⟩ : I ⟶ V) (⟨f'⟩ : I' ⟶ V') := by
  cases hI
  cases hV
  cases hf
  exact HEq.rfl

universe w

/-- A matching map for two conditions is a matching map for the first. -/
theorem existsMatchingMap_left {E : Type*} {_ : Category* E} {_ : Abelian E}
    {_ : HasDerivedCategory.{w} E} {M G : E} {d : M ⟶ G} {LU : DerivedCategory.{w} E}
    {condition condition' : NormalChartTransitivityData d LU → Prop} {ChartMap : Type w}
    {normalize : ChartMap → Prop}
    (hm : NormalChartTransitivityData.existsMatchingMap
      (fun data => condition data ∧ condition' data) normalize) :
    NormalChartTransitivityData.existsMatchingMap condition normalize := by
  rw [NormalChartTransitivityData.existsMatchingMap_iff] at hm ⊢
  obtain ⟨chart, m, h1, h2, h3⟩ := hm
  exact ⟨chart, m, h1, h2, h3.1⟩

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A chart map represented along a normalized comparison of the dual quotient realizes the
comparison with the derived-dual Picard stack, for every family of chart models whose
quotient, atlas and chart map on this chart are the given ones. -/
theorem realizesConeChartPicardComparison_of_data {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (chart : RelativeConeEmbeddingChart p) {H : QuasicoherentSheaf chart.U}
    (d : @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion) ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree chart.U H.obj)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1}))) ℤ)
    (shared : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X
      (twoFibreProductStack shared.projection chart.toSource))
    (hc : shared.cotangent chart = H) (hd : HEq (shared.differential chart) d.hom)
    (hq : shared.quotient chart = conormalTranslationQuotient d)
    (ha : HEq (shared.atlas chart) (conormalTranslationQuotient_chartAtlas d hH).choose)
    (he : HEq ((shared.equivariant chart).φ ≫
        TauCeti.Stack.twoFiberProduct.fst.{1,0} shared.projection chart.toSource)
      (φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} shared.projection chart.toSource)) :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := site.structureSheafAsSmall.{0,1,1}
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj ((goodTruncationArrow _).obj Krep)
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
    let additiveK := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    ∀ [HasDerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})]
      (n : shared.normal.toSchPseudofunctor.CoGrothendieck ⥤
        (abelianQuotientStack J t.left t.right t.hom).CoGrothendieck)
      (g : _)
      (g' : abelianQuotientStack J t.left t.right t.hom ⟶ picardStackOfComplex J additiveK)
      (dmap : picardStackOfComplex J additiveK ⟶
        dmStackDualPicard F hF hStk site hDM v (A.cotangentObject hDM hS)),
      IsAdditiveQuotientPushforward J (goodTruncationArrowMapIso W Krep).hom g →
      HEq g' g.toStrongTrans →
      ChartForwardData F hF hStk site hDM hS p A a chart d Krep shared.projection φ n →
      RealizesConeChartPicardComparison hS F hF hStk site p hDM a A shared chart Krep dmap
        (n ⋙ map g' ⋙ map dmap) := by
  refine fun {_} n g g' dmap hg hg' hdata => ?_
  obtain ⟨pH, pE, s, idH, idE, -, -, -, hnorm, halong⟩ := hdata.exists_slice
  obtain ⟨G, gm, z, hz, hgH, hgE, -, hover⟩ := halong.realizes
  obtain ⟨α, -⟩ := hover.exists_iso
  cases hgH
  cases hgE
  have hn := hnorm.normalized g g' hg hg'
  clear hnorm halong hover hz z
  refine Exists.elim hn fun hG h0 => ?_
  clear hn
  refine Exists.elim h0 fun dQC h1' => ?_
  clear h0
  refine Exists.elim h1' fun s' h2' => ?_
  clear h1'
  refine h2'.elim fun hH' h3 => ?_
  clear h2'
  refine h3.elim fun hdQC h4 => ?_
  clear h3
  refine h4.elim fun hs' h => ?_
  clear h4
  subst hH'
  cases hdQC
  cases hs'
  refine Exists.elim h fun rEt h => ?_
  refine Exists.elim h fun rFl h => ?_
  refine Exists.elim h fun eEt h => ?_
  refine Exists.elim h fun eFl h => ?_
  refine Exists.elim h fun vU h => ?_
  refine Exists.elim h fun square h => ?_
  refine Exists.elim h fun restrictionEt h => ?_
  refine Exists.elim h fun restrictionFl h => ?_
  refine h.elim fun h1 h => ?_
  refine h.elim fun h2 h => ?_
  refine Exists.elim h fun restrictedLinear h => ?_
  refine Exists.elim h fun cmp h => ?_
  refine h.elim fun hcmp hmatch => ?_
  refine ⟨⟨hG, dQC, ?_, rEt, rFl, eEt, eFl, vU, square, restrictionEt, restrictionFl,
    h1, h2, ?_⟩⟩
  · exact quasicoherentHom_heq rfl hc.symm hd.symm
  · intro normalizedChartMap
    have hm := existsMatchingMap_left hmatch
    have HP := flatChart_point_heq F hF hStk site p chart (shared.conormalQC chart) dQC dQC HEq.rfl
    have hqq := HP.1
    have ht := HP.2.1
    have hoM := HP.2.2.1
    have hoG := HP.2.2.2.1
    have hmp := HP.2.2.2.2.1
    have hdl := HP.2.2.2.2.2.1
    have had := HP.2.2.2.2.2.2
    with_reducible
      refine exists_coneChartQuotient_of_eq dQC (shared.atlas chart) _ dmap _ _ _ hH hq ha φ _ he
        n g' rfl G gm s' cmp restrictedLinear ⟨α⟩ hcmp hqq rfl rfl HEq.rfl HEq.rfl ?_ ?_ ?_ ?_ ?_
    · with_reducible exact had
    · with_reducible exact ht
    · exact rfl
    · intro lin' cmp' e₁ e₂
      with_reducible
        refine existsMatchingMap_roof_transport _ hqq ?_ ?_ ?_ ?_ ?_ hoM hoG hmp hdl e₁ e₂ ?_ ?_ hm
      · exact HEq.rfl
      · exact HEq.rfl
      · exact HEq.rfl
      · exact HEq.rfl
      · exact HEq.rfl
      · with_reducible exact rfl
      · with_reducible
          exact flatChart_normalizedMap_heq F hF hStk site hDM hS p A a chart
            (shared.conormalQC chart) hG dQC rEt rFl eEt eFl vU square
    · intro E' pm' e₁ e₂
      have hp := pointModel_points_heq hqq rfl rfl HEq.rfl had ht e₁ e₂
      have g₁ := isChartFlatDualPointIdentification_transport F site hqq _ _ rfl hp.1 idH
      have g₂ := isChartFlatDualPointIdentification_transport F site hqq _ _ rfl hp.2 idE
      with_reducible exact ⟨g₁, g₂⟩

end HodgeAtoms.Stack.CotangentLocal
