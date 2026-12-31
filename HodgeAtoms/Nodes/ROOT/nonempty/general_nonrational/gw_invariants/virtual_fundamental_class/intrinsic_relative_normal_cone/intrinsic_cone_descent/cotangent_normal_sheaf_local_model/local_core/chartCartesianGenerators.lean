module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCartesianModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.square_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe w u

open CategoryTheory.Sheaf
open scoped AlgebraicGeometry
attribute [local instance] _root_.Child1
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W




open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
/-- The differential on ideal generators gives a cochain model at the specified Cartesian lift. -/
theorem chartCartesianModel_exists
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
    (rU : uliftModulePresheaf.{u+1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U M)
    (smooth : (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj (P.cotangentObject hP hS) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (hc : isChartConormalEnd chart.i I M rU closed) :
  letI := chart.isClosedImmersion
  let ηi := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
  let LP := P.cotangentObject hP hS
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing chart.P))) 0
  ∀ (μ : (modulePullback _ _ ηi).obj (H.obj LP) ⟶ G),
    isChartSmoothEnd ηi LP G μ smooth →
  let Z := Spec (.of (ULift.{u} ℤ))
  let k := specULiftZIsTerminal.from chart.P
  let hZ := schemeStack_isDeligneMumford Z
  let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap k) hP
    hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
  let hterm := (smoothChartAbsoluteDerivationTerminal chart.toTarget).choose
  let ecell := (smoothChartAbsoluteDerivationTerminal chart.toTarget).choose_spec.some
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap k) hZ hP
  let m := (@dmCotangentPresentationIso (schemeStack chart.P) (schemeStack Z) hP hZ
        (schemeStackMap k) Aabs locP).hom ≫
      (dmDerivedPullbackIdentityIso (schemeStack chart.P) hP).inv.app
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hZ.isAlgebraicStack Aabs locP) ≫
      (@RelativeDmCotangentDescent (schemeStack chart.P) (schemeStack Z) (schemeStack chart.P) S
        hP hP hZ.isAlgebraicStack hS (schemeStackMap k) chart.toTarget (𝟙 _) hterm ecell Aabs P locP locP).val
  let Ω := (sheafDifferentialPair φ.structureMap).1
  let γ := H.map (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose) ≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω
  (∀ z : Ω ⟶ H.obj LP, γ ≫ z = H.map m →
  ∀ (W : chart.P.Opens) (x : Γ(chart.i.ker.sheaf,W)),
  let Y := OpenAt chart.U (chart.i ⁻¹ᵁ W)
  let q := (exists_chartPullbackPoint chart.i W).choose
  (μ.val.app (op Y)).hom (modulePullbackPointValue ηi (H.obj LP) q
    ((z.val.app (op (OpenAt chart.P W))).hom ((sheafDifferentialPair φ.structureMap).2.d
      (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism chart.P)).hom.app
        (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (chart.i.ker.sheafι.app W x)))))) =
  (d.val.app (op Y)).hom
    (cast (etaleZariskiDirectImage_obj_eq_top chart.U M (chart.i ⁻¹ᵁ W))
      (rU.hom.app (op (chart.i ⁻¹ᵁ W)) (ULift.up (chart.i.pullbackSections chart.i.ker.sheaf W x))))) →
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
    ∃ c, chartCochainAt hS chart hU hP P U I d smooth closed c B Pmap := by
  let := chart.isClosedImmersion
  intro ηi LP H μ hs Z k hZ Aabs hterm ecell φ m Ω γ hsection
    sU sP sS idU idP idS hIdU hIdP hIdS sqCell B hBase Pmap hb u₀ ep he hcart hM hG
  refine chartCartesianModel_of_squareTest hS chart hU hP P U I d rU smooth closed hc
    B hBase Pmap hb he hcart hM hG ?_
  let cellI := (Bicategory.rightUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).trans
    (Bicategory.leftUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).symm
  let cellP := (Bicategory.rightUnitor (a := sP) (b := sS) chart.toTarget).trans
    (Bicategory.leftUnitor (a := sP) (b := sS) chart.toTarget).symm
  let pCech := relativeCechSquareSourceMap hP.isAlgebraicStack hU.isAlgebraicStack
    idP idU hIdP hIdU (schemeStackMap chart.i) (schemeStackMap chart.i) cellI
    P.source B.source Pmap.sourceMap Pmap.sourceComm
  let dP := relativeCechSquareSourceMap hS hP.isAlgebraicStack idS idP hIdS hIdP
    chart.toTarget chart.toTarget cellP P.base P.source P.chartMap P.chartComm
  let RB := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech (schemeStack chart.U) hU.isAlgebraicStack B.source)
  let fp := SimplicialSpaceEtaleSite.ringedToposMorphism pCech
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pCech)
  let fdP := SimplicialSpaceEtaleSite.ringedToposMorphism dP
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dP)
  let εP := relativeCotangentAugmentation hP.isAlgebraicStack idP hIdP P.source hP
  let εB := relativeCotangentAugmentation hU.isAlgebraicStack idU hIdU B.source hU
  let Hsq := Pmap.totalSquares hP hU hS hS
  let cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB) :=
    Hsq.2.choose_spec.choose_spec.choose
  let locPC := cechSiteHasDerivedCategory (representedSmoothCech (schemeStack chart.P) hP.isAlgebraicStack P.source)
  let locBC := cechSiteHasDerivedCategory (representedSmoothCech (schemeStack chart.U) hU.isAlgebraicStack B.source)
  obtain ⟨rZ,cZ,hρ⟩ := @chartAbsolute_counit chart.P Z S hP hZ hS specULiftZIsTerminal
    k chart.toTarget Aabs P hterm ecell locP
  rw [Adjunction.homEquiv_counit, ringedToposCotangentBaseChange_def] at hρ
  let b := RingedToposMorphism.squareBaseRingMap φ fdP rZ εP cZ
  have hx := qObj_cotangentCochainComplexOfSheafMap_isLE φ
  with_reducible_and_instances
    have app := @chartSquareSectionTest_of_absolute chart.U chart.P chart.i chart.isClosedImmersion
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB _ _ locU locP locBC locPC
      fp fdP εP εB cmp M G d rU
    have app' := app (by with_unfolding_all exact smooth) φ.structureMap hx
  dsimp only [LP, RelativeDmCotangentPresentation.cotangentObject, relativeCotangentDescentObject.ofRingedTopos,
    dmStackDerivedPullback, dmEtaleCotangentComplex, ringedToposCotangentComplex,
    CategoryTheory.Functor.id_obj] at m hρ μ hs
  dsimp only [fdP, dP, presentationCechMap, ringedToposCotangentComplex] at b hρ app' ⊢
  with_reducible_and_instances
    have step := app' m
    refine step μ b.1 b.2 ?_ ?_ ?_
  · dsimp only [dmStackDerivedPullback, b, m, εP, φ, fdP, dP, presentationCechMap, representedSmoothCech,
      RelativeDmCotangentPresentation.cotangentObject, relativeCotangentDescentObject.ofRingedTopos,
      dmEtaleCotangentComplex, ringedToposCotangentComplex, CategoryTheory.Functor.id_obj]
    with_reducible_and_instances exact hρ
  · with_reducible_and_instances exact hs
  · dsimp only [γ, Ω, H, LP, ηi, φ, m, fdP, dP, εP, presentationCechMap,
      RelativeDmCotangentPresentation.cotangentObject, relativeCotangentDescentObject.ofRingedTopos,
      dmEtaleCotangentComplex, ringedToposCotangentComplex, CategoryTheory.Functor.id_obj] at hsection ⊢
    with_reducible_and_instances exact hsection

end HodgeAtoms.Stack.CotangentLocal
