module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSmoothEndTransport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCartesianGenerators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartAbsoluteTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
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
/-- Transport the chart model to a Cartesian lift of another ambient presentation. -/
theorem chartCartesianModel_transport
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
  ∀ (P' : RelativeDmCotangentPresentation chart.toTarget),
  let i := dmCotangentIdentitySquareIso hP hS chart.toTarget P P'
  let smooth' := ((dmStackDerivedPullback (schemeStackMap chart.i) hP hU).mapIso i.symm) ≪≫ smooth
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
      (hBase : B.base = P'.base)
      (Pmap : RelativeDmCotangentPresentationMap P' B (schemeStackMap chart.i) idS sqCell),
    Pmap.baseMap = eqToHom (congrArg SmoothAtlas.U hBase) →
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P'.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id P'.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj P'.base.U)
    let ep := Bicategory.whiskerRightIso u₀ P'.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack P'.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P'.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack P'.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P'.base.map).symm
    HEq Pmap.baseComm ep →
    IsTwoCartesian (A := schemeStack B.source.U) (B := schemeStack chart.U) (C := schemeStack P'.source.U) (D := schemeStack chart.P) B.source.map (schemeStackMap Pmap.sourceMap) (schemeStackMap chart.i) P'.source.map →
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) M →
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)) G →
    ∃ c, chartCochainAt hS chart hU hP P' U I d smooth' closed c B Pmap := by
  let := chart.isClosedImmersion
  intro ηi LP H μ hs Z k hZ Aabs hterm ecell φ m Ω γ hsection P' i smooth'
    sU sP sS idU idP idS hIdU hIdP hIdS sqCell B hBase Pmap hb u₀ ep he hcart hM hG
  let μ' := (modulePullback _ _ ηi).map (H.map i.inv) ≫ μ
  have hs' : isChartSmoothEnd ηi (P'.cotangentObject hP hS) G μ' smooth' := by
    exact isChartSmoothEnd_transport ηi LP G μ smooth hs (P'.cotangentObject hP hS) i
  refine chartCartesianModel_exists hS chart hU hP P' U I d rU smooth' closed hc
    μ' hs' ?_ B hBase Pmap hb he hcart hM hG
  intro z hz W x
  have htransport := chartAbsoluteTransport hP hZ hS Aabs P P' hterm ecell
  have hz' : γ ≫ (z ≫ H.map i.inv) = H.map m := by
    rw [← Category.assoc, hz]
    refine (H.map_comp _ i.inv).symm.trans ?_
    exact congrArg H.map ((congrArg (fun f => f ≫ i.inv) htransport.symm).trans
      (by change (m ≫ i.hom) ≫ i.inv = m; rw [Category.assoc, i.hom_inv_id, Category.comp_id]))
  have hx := hsection (z ≫ H.map i.inv) hz' W x
  let Y := OpenAt chart.U (chart.i ⁻¹ᵁ W)
  let q := (exists_chartPullbackPoint chart.i W).choose
  exact (congrArg (μ.val.app (op Y)).hom
    (modulePullbackPointValue_naturality ηi (H.map i.inv) q
      ((z.val.app (op (OpenAt chart.P W))).hom ((sheafDifferentialPair φ.structureMap).2.d
        (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism chart.P)).hom.app
          (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (chart.i.ker.sheafι.app W x))))))).trans hx

end HodgeAtoms.Stack.CotangentLocal
