module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.isChartConormalCochainModel.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedSquareToExtendedCotangent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_isos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.augmentation_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_double_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_cochain
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

attribute [local instance] _root_.Child1
open scoped Bicategory

set_option backward.isDefEq.respectTransparency false in
theorem isRingedSquareConormalModel_of_cartesian
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (P : RelativeDmCotangentPresentation chart.toTarget)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))]
    {M G : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))}
    (d : M ⟶ G) :
  let EU := SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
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
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) M →
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) G →
    let cellI := (Bicategory.rightUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).trans
      (Bicategory.leftUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).symm
    let cellS := (ρ_ idS) ≪≫ (λ_ idS).symm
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
    let locPC := cechSiteHasDerivedCategory (representedSmoothCech (schemeStack chart.P) hP.isAlgebraicStack P.source)
    let locBC := cechSiteHasDerivedCategory (representedSmoothCech (schemeStack chart.U) hU.isAlgebraicStack B.source)
    ∀ (smooth : (Sheaf.ringedToposTotalLeftPullback _ _ ηi).obj
        ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{u + 1} fdP)) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
      (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (ringedToposCotangentComplex.{u + 1} ηi) ≅
        ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧),
    HasRingedConormalEndpoints.{u + 1} fp fdP εP εB ηi cmp d smooth closed →
      ∃ cB, isRingedSquareConormalModel.{u + 1} fp fq fdP fdB εP εB ηi δ cmp d smooth closed cB := by
  intro EU sU sP sS idU idP idS hIdU hIdP hIdS sqCell B hBase Pmap hb u₀ ep he hcart hM hG
    cellI cellS cellP cellB pCech qCech dP dB RP RB fp fq fdP fdB εP εB ηi Hsq δ cmp
    locPC locBC smooth closed endpoints
  have hq := isIso_structureMap_identityAtlas hS hIdS P.base B.base
    hBase Pmap.baseMap hb Pmap.baseComm he
  have hbc := Pmap.isIso_chartClosedBaseChange hP hU hS hS
    (etaleCover_of_isTwoCartesian (X := schemeStack chart.U) (P := chart.P) (U := P.source.U) (V := B.source.U) (schemeStackMap chart.i) P.source.map B.source.map (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart)
  refine isRingedSquareConormalModel_of_endpoints.{u + 1} fp fq fdP fdB εP εB ηi δ cmp d
    smooth closed ?_ ?_ ?_ ?_ ?_ endpoints
  · unfold fq qCech cellS idS sS
    exact hq
  · exact relativeDmCotangentDescent_counit_isIso P hP hS
  · exact hbc
  · exact relativeCotangentAugmentation_preservesFiniteLimits hU B.source
  · exact relativeCechQuasicoherentDoubleUnitIso hU.isAlgebraicStack idU hIdU B.source hU d hM hG _

set_option backward.isDefEq.respectTransparency false in
theorem isChartConormalCochainModel_of_generators
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))]
    {M G : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))}
    (d : M ⟶ G)
    (smooth : (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj (P.cotangentObject hP hS) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
  let EU := SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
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
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) M →
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) G →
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
    let rUB : U.cotangentObject hU hS ⟶ B.cotangentObject hU hS :=
      (dmDerivedPullbackIdentityIso (schemeStack chart.U) hU).inv.app (U.cotangentObject hU hS) ≫
        (RelativeDmCotangentDescent hU hU hS hS
          (chart.toSource.vcomp p) (chart.toSource.vcomp p) idU idS
          ((Bicategory.leftUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).trans
            (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm)
          U B).val
    let closedEtale :=
      (DerivedCategory.TStructure.t.truncGE (-1)).mapIso (schemeCotangentPresentationIso chart.i I) ≪≫
        closed
    HasRingedConormalEndpoints.{u + 1} fp fdP εP εB ηi cmp d smooth closedEtale →
      ∃ cB : B.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d)),
        isChartConormalCochainModel hS chart hU hP P U I d smooth closed (rUB ≫ cB) := by
  intro EU sU sP sS idU idP idS hIdU hIdP hIdS sqCell B hBase Pmap hb u₀ ep he hcart hM hG
    cellI cellS cellP cellB pCech qCech dP dB RP RB fp fq fdP fdB εP εB ηi Hsq δ cmp ModP ModB
    lsP lsB locPC locBC rUB closedEtale endpoints
  refine Exists.imp (fun cB hcB => isChartConormalCochainModel_of_ringed hS chart hU hP P U I d smooth closed
    B hBase Pmap hb he cB hcB) ?_
  exact isRingedSquareConormalModel_of_cartesian hS chart hU hP P d B hBase Pmap hb he hcart hM hG
    smooth closedEtale endpoints

end HodgeAtoms.Stack
