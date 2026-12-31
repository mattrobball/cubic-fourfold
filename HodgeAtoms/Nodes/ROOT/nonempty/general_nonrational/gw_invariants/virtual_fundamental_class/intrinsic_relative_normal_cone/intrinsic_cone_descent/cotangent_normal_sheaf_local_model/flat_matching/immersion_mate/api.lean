module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_mate.closed_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_mate.descended_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_application
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.change_middle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_squares.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_normalized
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeCotangentPresentationIso
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

attribute [local instance] _root_.Child1

open CategoryTheory.Pretriangulated

section
variable {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
  (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
  (hU : IsDeligneMumford (schemeStack chart.U)) (hP : IsDeligneMumford (schemeStack chart.P))
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack chart.U)))))]
  (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
  (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))

set_option backward.isDefEq.respectTransparency false in
theorem chartImmersion_normalized_heq
    (J : RelativeDmCotangentPresentation (schemeStackMap chart.i))
    (w : U.cotangentObject hU hS ⟶ J.cotangentObject hU hP.isAlgebraicStack)
    (hw : HEq ((dmDerivedPullbackIdentityIso (schemeStack chart.U) hU).inv.app
          (U.cotangentObject hU hS) ≫
        (RelativeDmCotangentDescent hU hU hS hP.isAlgebraicStack (chart.toSource.vcomp p)
          (schemeStackMap chart.i) (𝟙 _) chart.toTarget
          ((Bicategory.leftUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
            (b := S.toSchPseudofunctor) (chart.toSource.vcomp p)) ≪≫
            chart.overTarget.symm) U J).val) w) :
    HEq (normalChartImmersionCotangentMap hS chart hU hP U I ≫
      (schemeCotangentPresentationIso chart.i I).inv)
        (w ≫ (dmCotangentPresentationIso hU hP (schemeStackMap chart.i) J).inv) := by
  have h := chartImmersion_normalized hS chart hU hP U I J
  rw [normalChartImmersionCotangentMap_eq hS chart hU hP U J, eq_of_heq hw] at h
  exact heq_of_eq h
end

set_option backward.isDefEq.respectTransparency false in
attribute [local irreducible] relativeCechAlgebraicSpaceModels relativeCechDiagram
  SimplicialSpaceEtaleSite.ringedToposMorphism in
/-- On the Cartesian lift the normalized immersion map pulls back to the
change of base ring on the total site, followed at the source by the counit. -/
theorem chartImmersion_counit
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
    [locU : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
  let sU := (schemeStack chart.U).toSchPseudofunctor
  let sP := (schemeStack chart.P).toSchPseudofunctor
  let sS := S.toSchPseudofunctor
  let idU : sU ⟶ sU := 𝟙 _
  let idP : sP ⟶ sP := 𝟙 _
  let idS : sS ⟶ sS := 𝟙 _
  let hIdU := stackIdentity_isRepresentable (schemeStack chart.U)
  let hIdP := stackIdentity_isRepresentable (schemeStack chart.P)
  let hIdS := stackIdentity_isRepresentable S
  let sqCell : schemeStackMap chart.i ≫ chart.toTarget ≅
      chart.toSource.vcomp p ≫ idS :=
    chart.overTarget ≪≫ (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm
  ∀ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
      (hBase : B.base = P.base)
      (Pmap : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i) idS sqCell),
    Pmap.baseMap = eqToHom (congrArg SmoothAtlas.U hBase) →
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id P.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj P.base.U)
    let ep := Bicategory.whiskerRightIso u₀ P.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map).symm
    HEq Pmap.baseComm ep →
    IsTwoCartesian (A := schemeStack B.source.U) (B := schemeStack chart.U) (C := schemeStack P.source.U) (D := schemeStack chart.P) B.source.map (schemeStackMap Pmap.sourceMap) (schemeStackMap chart.i) P.source.map →
    let cellI := (Bicategory.rightUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).trans
      (Bicategory.leftUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).symm
    let cellS := (Bicategory.rightUnitor (a := sS) (b := sS) idS).trans
      (Bicategory.leftUnitor (a := sS) (b := sS) idS).symm
    let cellP := (Bicategory.rightUnitor (a := sP) (b := sS) chart.toTarget).trans
      (Bicategory.leftUnitor (a := sP) (b := sS) chart.toTarget).symm
    let cellB := (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).trans
      (Bicategory.leftUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm
    let pCech := relativeCechSquareSourceMap hP.isAlgebraicStack hU.isAlgebraicStack
      idP idU hIdP hIdU (schemeStackMap chart.i) (schemeStackMap chart.i) cellI
      P.source B.source Pmap.sourceMap Pmap.sourceComm
    let qCech := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
      idS idS cellS P.base B.base Pmap.baseMap Pmap.baseComm
    let dP := relativeCechSquareSourceMap hS hP.isAlgebraicStack idS idP hIdS hIdP
      chart.toTarget chart.toTarget cellP P.base P.source P.chartMap P.chartComm
    let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack idS idU hIdS hIdU
      (chart.toSource.vcomp p) (chart.toSource.vcomp p) cellB B.base B.source B.chartMap B.chartComm
    let RP := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech (schemeStack chart.P) hP.isAlgebraicStack P.source)
    let RB := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech (schemeStack chart.U) hU.isAlgebraicStack B.source)
    let fp := SimplicialSpaceEtaleSite.ringedToposMorphism pCech
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pCech)
    let fq := SimplicialSpaceEtaleSite.ringedToposMorphism qCech
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qCech)
    let fdP := SimplicialSpaceEtaleSite.ringedToposMorphism dP
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dP)
    let fdB := SimplicialSpaceEtaleSite.ringedToposMorphism dB
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dB)
    let εP := relativeCotangentAugmentation hP.isAlgebraicStack idP hIdP P.source hP
    let εB := relativeCotangentAugmentation hU.isAlgebraicStack idU hIdU B.source hU
    let ηi := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    let Hsq := Pmap.totalSquares hP hU hS hS
    let δ : Sheaf.RingedToposMorphism.Iso (fdP.comp fp) (fq.comp fdB) := Hsq.1.choose_spec.choose
    let cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB) :=
      Hsq.2.choose_spec.choose_spec.choose
    let ModP := SheafOfModules.{u + 1} (ringCatSheaf RP)
    let ModB := SheafOfModules.{u + 1} (ringCatSheaf RB)
    let lsP := derivedSheafLocallySmall (ringCatSheaf RP)
    let lsB := derivedSheafLocallySmall (ringCatSheaf RB)
    let locPC : HasDerivedCategory.{u + 1} ModP :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso ModP (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModP))
    let locBC : HasDerivedCategory.{u + 1} ModB :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso ModB (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModB))
    let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
    let L := Sheaf.ringedToposTotalLeftPullback RU RB εB
    let adj := (Sheaf.derivedPullbackDirectImageAdjunction.{u+1} RU RB εB).derivedAdj
    let bc := ringedToposCotangentBaseChange.{u+1} ηi fp εP εB (ringedToposIsoSymm cmp)
    let m := Sheaf.RingedToposMorphism.squareBaseRingMap fdP fdB fq fp δ
    let v := normalChartImmersionCotangentMap hS chart hU hP B I ≫
      (schemeCotangentPresentationIso chart.i I).inv
    let LB := ringedToposCotangentComplex.{u+1} fdB
    let LI := ringedToposCotangentComplex.{u+1} ηi
    ∃ (v₀ : (unboundedTotalDirectImage εB).obj LB ⟶ LI) (z : (Sheaf.ringedInverseImage fdB.geometric).obj
          (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech S hS B.base)) ⟶ (Sheaf.ringedInverseImage fp.geometric).obj RP)
      (hz : z ≫ fp.structureMap = fdB.structureMap),
      m.1 ≫ z = (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap ∧
      HEq v v₀ ∧ HEq (L.map v₀ ≫ bc) (adj.counit.app LB ≫
        cotangentIdentityChange.{u+1} fdB.structureMap fp.structureMap z hz) := by
  dsimp only
  intro B hBase Pmap hb he hcart
  have h := chartImmersion_descended_data_aux hS chart hU hP P I B hBase Pmap hb he hcart
  dsimp only at h
  refine h.elim fun z hz' => hz'.elim fun hz hh => ?_
  have hz2 := hh.2
  let := cechSiteHasDerivedCategory
    (representedSmoothCech (schemeStack chart.U) hU.isAlgebraicStack B.source)
  let J : RelativeDmCotangentPresentation (schemeStackMap chart.i) :=
    ⟨P.source, B.source, Pmap.sourceMap, Pmap.sourceComm,
      etaleCover_of_isTwoCartesian (X := schemeStack chart.U) (P := chart.P)
        (U := P.source.U) (V := B.source.U) (schemeStackMap chart.i) P.source.map
        B.source.map (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart⟩
  have Hsq := Pmap.totalSquares hP hU hS hS
  have hn := chartImmersion_normalized_heq hS chart hU hP B I J
  dsimp only [RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmEtaleCotangentComplex,
    dmStackDerivedPullback, presentationCechMap, schemeCotangentPresentationIso] at hn hz2 ⊢
  have hnorm := hn _ hz2
  refine ⟨_, z, hz, hh.1, hnorm, ?_⟩
  have hgen := chartClosedCounit_comp hU hP (schemeStackMap chart.i) J Hsq.2.choose
    Hsq.2.choose_spec.choose Hsq.2.choose_spec.choose_spec.choose
    Hsq.2.choose_spec.choose_spec.choose_spec
  dsimp only [presentationCechMap] at hgen
  apply heq_of_eq
  exact hgen _ _

end HodgeAtoms.Stack
