module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_application
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.change_middle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_squares.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.augmentation_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_double_unit
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.exact_single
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

/-- The projection through the bottom truncation is natural in the
chosen presentation of the closed cotangent complex. -/
theorem chartClosed_transport {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory.{w} E]
    {X Y I J M N : DerivedCategory E} (r : X ⟶ Y) (b : X ⟶ I) (b' : Y ⟶ I)
    (e : J ≅ I) (c : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅ M) (s : M ⟶ N)
    (hb : r ≫ b' = b) :
    let t := DerivedCategory.TStructure.t (C := E)
    b ≫ ((t.truncGEπ (-1)).app I ≫ c.hom) ≫ s =
      r ≫ (b' ≫ e.inv) ≫ (t.truncGEπ (-1)).app J ≫ ((t.truncGE (-1)).mapIso e ≪≫ c).hom ≫ s := by
  intro t
  rw [← hb]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← (t.truncGEπ (-1)).naturality_assoc, Functor.id_map, e.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The ambient map at the chosen lift is the mate of cotangent base change. -/
theorem chartAmbient_mate
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (P : RelativeDmCotangentPresentation chart.toTarget)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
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
      (Pmap : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i) idS sqCell),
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
    normalChartAmbientCotangentMap hS chart hU hP P B =
      ringedToposCotangentDescendedMap εP εB ηi fp fq fdP fdB cmp δ := by
  intro sU sP sS idU idP idS hIdU hIdP hIdS sqCell B Pmap
    cellI cellS cellP cellB pCech qCech dP dB RP RB fp fq fdP fdB εP εB ηi Hsq δ cmp ModP ModB
    lsP lsB locPC locBC
  have hR := (relativeDmCotangent_pasting hP hU hU hS hS hS (schemeStackMap chart.i) idS idU idS
    sqCell ((Bicategory.leftUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)) ≪≫ (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm) P B B).2.2 Pmap
  unfold normalChartAmbientCotangentMap
  exact hR.trans (Pmap.cotangentMap_def hP hU hS hS)

set_option backward.isDefEq.respectTransparency false in
/-- Transport the normalized comparison through a change of middle and
closed objects, using the mate and counit descriptions on the lift. -/
theorem chartComparison_of_ringed
    {CU CP CB CPcech CS CS' : Type w}
    [SmallCategory CU] [SmallCategory CP] [SmallCategory CB]
    [SmallCategory CPcech] [SmallCategory CS] [SmallCategory CS']
    {JU : GrothendieckTopology CU} {JP : GrothendieckTopology CP}
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS} {JS' : GrothendieckTopology CS'}
    [JU.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JP.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify JU AddCommGrpCat.{w}] [JU.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JP AddCommGrpCat.{w}] [JP.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify JB AddCommGrpCat.{w}] [JB.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JPcech AddCommGrpCat.{w}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS AddCommGrpCat.{w}] [JS.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS' AddCommGrpCat.{w}] [JS'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {RU : Sheaf JU CommRingCat.{w}} {RP : Sheaf JP CommRingCat.{w}}
    {RB : Sheaf JB CommRingCat.{w}} {RPcech : Sheaf JPcech CommRingCat.{w}}
    {RS : Sheaf JS CommRingCat.{w}} {RS' : Sheaf JS' CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RU))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RP))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fq : Sheaf.RingedToposMorphism RS RS')
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (fdB : Sheaf.RingedToposMorphism RS' RB)
    (εP : Sheaf.RingedToposMorphism RP RPcech)
    (εB : Sheaf.RingedToposMorphism RU RB)
    (ηi : Sheaf.RingedToposMorphism RP RU)
    (δ : Sheaf.RingedToposMorphism.Iso (fdP.comp fp) (fq.comp fdB))
    (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    {M G : SheafOfModules.{w} (ringCatSheaf RU)} (d : M ⟶ G)
    (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj
        ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{w} fdP)) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (cB : (unboundedTotalDirectImage εB).obj (ringedToposCotangentComplex.{w} fdB) ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))
    {U I : DerivedCategory (SheafOfModules.{w} (ringCatSheaf RU))}
    (r : U ⟶ (unboundedTotalDirectImage εB).obj (ringedToposCotangentComplex fdB))
    (a : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj
      ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex fdP)) ⟶ U)
    (b : U ⟶ I)
    (closedI : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (e : ringedToposCotangentComplex ηi ≅ I)
    (b' : (unboundedTotalDirectImage εB).obj (ringedToposCotangentComplex fdB) ⟶ I) :
  let EU := SheafOfModules.{w} (ringCatSheaf RU)
  let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
  let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
  let βB := fp.structureMap
  let baseMap := Sheaf.RingedToposMorphism.squareBaseRingMap.{w} fdP fdB fq fp δ
  let pullLeftB := Sheaf.ringedToposTotalLeftPullback RU RB εB
  let adjB := (Sheaf.derivedPullbackDirectImageAdjunction.{w} RU RB εB).derivedAdj
  let LBcech := ringedToposCotangentComplex.{w} fdB
  let closedBC := ringedToposCotangentBaseChange.{w} ηi fp εP εB (ringedToposIsoSymm cmp)
  let tU := DerivedCategory.TStructure.t (C := EU)
  let closed := (tU.truncGE (-1)).mapIso e ≪≫ closedI
  isRingedSquareConormalModel fp fq fdP fdB εP εB ηi δ cmp d smooth closed cB →
  IsIso (adjB.unit.app ((DerivedCategory.singleFunctor EU (-1)).obj M)) →
  IsIso (ringedToposSinglePullbackComparison εB (-1) M) →
  a ≫ r = ringedToposCotangentDescendedMap εP εB ηi fp fq fdP fdB cmp δ →
  r ≫ b' = b →
  (∃ (v : (unboundedTotalDirectImage εB).obj LBcech ⟶ ringedToposCotangentComplex ηi)
    (z : _ ⟶ Bring) (hz : z ≫ βB = fdB.structureMap),
    baseMap.1 ≫ z = αB ∧ HEq (b' ≫ e.inv) v ∧
    HEq (pullLeftB.map v ≫ closedBC) (adjB.counit.app LBcech ≫
      cotangentIdentityChange fdB.structureMap βB z hz)) →
  Triangle.mk a b ((tU.truncGEπ (-1)).app I ≫ closedI.hom ≫
    ((DerivedCategory.singleFunctor EU 0).map d)⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
    distTriang (DerivedCategory EU) →
  isConormalTransitivityComparison d (Iso.refl _) a b smooth closedI (r ≫ cB) := by
  intro EU Bring αB βB baseMap pullLeftB adjB LBcech closedBC tU closed hB hm hs ha hb hv hd
  obtain ⟨v, z, hz, he, h, ht⟩ := hv
  have h' := eq_of_heq ht
  rw [← eq_of_heq h] at h'
  refine isConormalTransitivityComparison_of_ringedSquare fp fq fdP fdB εP εB ηi δ cmp
    d smooth closed cB r a b closedI z hz (b' ≫ e.inv) he hB hm hs ?_ ?_ h' ?_
  · exact ha.trans (ringedToposCotangentDescendedMap_apply εP εB ηi fp fq fdP fdB cmp δ)
  · exact chartClosed_transport r b b' e closedI _ hb
  · rw [Category.assoc]
    exact hd

/-- On the Cartesian lift the normalized ringed model respects transitivity. -/
theorem isConormalTransitivityComparison_of_lift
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
    ∀ cB : B.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d)),
    isRingedSquareConormalModel.{u+1} fp fq fdP fdB εP εB ηi δ cmp d
      (by with_unfolding_all exact smooth) (by with_unfolding_all exact closedEtale)
      (by with_unfolding_all exact cB) →
    let a := normalChartAmbientCotangentMap hS chart hU hP P U
    let b := normalChartImmersionCotangentMap hS chart hU hP U I
    Triangle.mk a b ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ closed.hom ≫
      ((DerivedCategory.singleFunctor EU 0).map d)⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
        distTriang (DerivedCategory EU) →
        isConormalTransitivityComparison d (Iso.refl _) a b smooth closed (rUB ≫ cB) := by
  intro EU sU sP sS idU idP idS hIdU hIdP hIdS sqCell B hBase Pmap hb u₀ ep he hcart hM
    cellI cellS cellP cellB pCech qCech dP dB RP RB fp fq fdP fdB εP εB ηi Hsq δ cmp ModP ModB
    lsP lsB locPC locBC rUB closedEtale cB hB a b hd
  obtain ⟨ha, hb'⟩ := chartCotangentMaps_changePresentation hS chart hU hP P U I B
  let bB := normalChartImmersionCotangentMap hS chart hU hP B I
  let e := schemeCotangentPresentationIso chart.i I
  let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
  let hf : PreservesFiniteLimits (Sheaf.modulePullback RU RB εB) :=
    relativeCotangentAugmentation_preservesFiniteLimits hU B.source
  let hcolim := Sheaf.modulePullback_preservesFiniteColimits RU RB εB
  have hs := singlePullbackComparison_exact_degree εB (-1) M
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction RU RB εB).derivedAdj
  have hm := relativeCechQuasicoherentSingleUnitIso hU.isAlgebraicStack idU hIdU B.source hU M hM adj (-1)
  have hA := ha.trans (chartAmbient_mate hS chart hU hP P B Pmap)
  have hI := chartImmersion_counit hS chart hU hP P I B hBase Pmap hb he hcart
  dsimp only [RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback, dmEtaleCotangentComplex] at smooth cB rUB a bB b closed e hd hA hb' hI ⊢
  with_reducible_and_instances
    have h := chartComparison_of_ringed.{u+1} fp fq fdP fdB εP εB ηi δ cmp d
      smooth cB rUB a b closed e bB
    exact h (by with_unfolding_all exact hB) hm hs (by with_unfolding_all exact hA)
      (by with_unfolding_all exact hb') hI hd

/-- The Cartesian chart gives a single comparison simultaneously satisfying
the cochain normalization and the two transitivity equations. -/
theorem isConormalTransitivityComparison_of_cartesian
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
    let a := normalChartAmbientCotangentMap hS chart hU hP P U
    let b := normalChartImmersionCotangentMap hS chart hU hP U I
    Triangle.mk a b ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ closed.hom ≫
      ((DerivedCategory.singleFunctor EU 0).map d)⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
        distTriang (DerivedCategory EU) →
      ∃ cB : B.cotangentObject hU hS ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d)),
        isChartConormalCochainModel hS chart hU hP P U I d smooth closed (rUB ≫ cB) ∧
        isConormalTransitivityComparison d (Iso.refl _) a b smooth closed (rUB ≫ cB) := by
  intro EU sU sP sS idU idP idS hIdU hIdP hIdS sqCell B hBase Pmap hb u₀ ep he hcart hM hG
    cellI cellS cellP cellB pCech qCech dP dB RP RB fp fq fdP fdB εP εB ηi Hsq δ cmp ModP ModB
    lsP lsB locPC locBC rUB closedEtale endpoints a b hd
  obtain ⟨cB, hB⟩ := isRingedSquareConormalModel_of_cartesian hS chart hU hP P d B hBase Pmap hb he
    hcart hM hG smooth closedEtale endpoints
  refine ⟨cB, isChartConormalCochainModel_of_ringed hS chart hU hP P U I d smooth closed
    B hBase Pmap hb he cB hB, ?_⟩
  exact isConormalTransitivityComparison_of_lift hS chart hU hP P U I d smooth closed
    B hBase Pmap hb he hcart hM cB hB hd

end HodgeAtoms.Stack
