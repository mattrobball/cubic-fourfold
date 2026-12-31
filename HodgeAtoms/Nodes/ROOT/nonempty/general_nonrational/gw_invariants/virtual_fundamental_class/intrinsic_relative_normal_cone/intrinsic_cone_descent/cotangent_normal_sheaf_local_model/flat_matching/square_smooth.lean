module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.chosen_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.square_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.natural_zariski
public section
open HodgeAtoms.Stack.CotangentLocal
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
attribute [local instance] _root_.Child1 cechSiteHasDerivedCategory

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
theorem chartSquareSectionTest_of_smooth {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
    letI := chart.isClosedImmersion
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let EU := SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
    let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
    let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
    let S₀ := DerivedCategory.singleFunctor EU 0
    let E := (@DerivedCategory.homologyFunctor _ _ _ locP 0).obj LP
    let g := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    ∀ (Ω : chart.P.Modules)
      (model : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf chart.P E)
      (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent),
    let V : QuasicoherentSheaf chart.U := ⟨_, hG⟩
    ∀ (δ : chart.i.conormal ⟶ V),
    let d₀ := δ.hom
    @IsSmoothChartConormalDifferential S hS chart.P chart.U chart.toTarget hP a locP chart.i chart.isClosedImmersion Ω model d₀ →
    ∀ (T : QuasicoherentSheaf chart.U ⥤ EU)
      (ρ : ∀ L : QuasicoherentSheaf chart.U, uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj L.obj.val ≅
        schemeEtaleZariskiModulePresheaf chart.U (T.obj L)),
      IsNaturalZariskiModel chart.U T ρ →
    let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
      letI := chart.isClosedImmersion
      chart.i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj chart.i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      ∀ (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf chart.U (T.obj chart.i.conormal)),
    HEq r.hom (conormalLift ≫ (ρ chart.i.conormal).hom) →
    ∀ (ν : (Sheaf.modulePullback _ _ g).obj E ⟶ T.obj V)
      (smooth : D.obj LP ≅ S₀.obj (T.obj V)),
    isChartModulePullbackMap chart.i Ω E (T.obj V) model (ρ V) ν →
    isChartSmoothEnd g LP (T.obj V) ν smooth →
    let f := presentationCechMap hP hS P
    let fdP := SimplicialSpaceEtaleSite.ringedToposMorphism f
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism f)
    let εP := relativeCotangentAugmentation hP.isAlgebraicStack (𝟙 (schemeStack chart.P).toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack chart.P)) P.source hP
    ∀ {CB : Type 1} [SmallCategory CB] {JB : GrothendieckTopology CB}
      [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
      [HasSheafify JB AddCommGrpCat.{1}] [JB.WEqualsLocallyBijective AddCommGrpCat.{1}]
      {RB : Sheaf JB CommRingCat.{1}} [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf RB))]
      (fp : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech (schemeStack chart.P) hP.isAlgebraicStack P.source)) RB)
      (εB : RingedToposMorphism (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor) RB)
      (cmp : RingedToposMorphism.Iso (εP.comp fp) (g.comp εB)),
      ChartSquareSectionTest chart.i fp fdP εP εB cmp (T.map δ) r smooth := by
  let := chart.isClosedImmersion
  intro hU hP P EU D LP S₀ E g Ω model hG V δ d₀ hd T ρ hn conormalIso conormalLift r hr
    ν smooth hν hs f fdP εP CB cat JB hJ hf hw RB locB fp εB cmp
  let Z := Spec (.of (ULift.{0} ℤ))
  let k := specULiftZIsTerminal.from chart.P
  let hZ := schemeStack_isDeligneMumford Z
  let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap k) hP
    hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
  let hterm := (smoothChartAbsoluteDerivationTerminal chart.toTarget).choose
  let ecell := (smoothChartAbsoluteDerivationTerminal chart.toTarget).choose_spec.some
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap k) hZ hP
  obtain ⟨rZ,cZ,hρ⟩ := @chartAbsolute_counit chart.P Z S hP hZ hS specULiftZIsTerminal
    k chart.toTarget Aabs P hterm ecell locP
  rw [Adjunction.homEquiv_counit, ringedToposCotangentBaseChange_def] at hρ
  let b := RingedToposMorphism.squareBaseRingMap φ fdP rZ εP cZ
  let m := (@dmCotangentPresentationIso (schemeStack chart.P) (schemeStack Z) hP hZ
        (schemeStackMap k) Aabs locP).hom ≫
      (dmDerivedPullbackIdentityIso (schemeStack chart.P) hP).inv.app
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hZ.isAlgebraicStack Aabs locP) ≫
      (@RelativeDmCotangentDescent (schemeStack chart.P) (schemeStack Z) (schemeStack chart.P) S
        hP hP hZ.isAlgebraicStack hS (schemeStackMap k) chart.toTarget (𝟙 _) hterm ecell Aabs P locP locP).val
  have hx := qObj_cotangentCochainComplexOfSheafMap_isLE φ
  with_reducible_and_instances
    have app := @chartSquareSectionTest_of_absolute chart.U chart.P chart.i chart.isClosedImmersion
      CB _ _ cat _ _ JB _ _ hJ _ _ hf hw _ _ _ _ RB _ _ locU locP locB _
      fp fdP εP εB cmp (T.obj chart.i.conormal) (T.obj V) (T.map δ) r
    have app' := app (by with_unfolding_all exact smooth) φ.structureMap hx
  dsimp only [E, LP, RelativeDmCotangentPresentation.cotangentObject, relativeCotangentDescentObject.ofRingedTopos,
    dmStackDerivedPullback, dmEtaleCotangentComplex, ringedToposCotangentComplex,
    CategoryTheory.Functor.id_obj] at m hρ ν hs hν
  dsimp only [fdP, f, presentationCechMap, ringedToposCotangentComplex] at b hρ app' ⊢
  with_reducible_and_instances
    have step := app' m
    refine step ν b.1 b.2 ?_ ?_ ?_
  · dsimp only [dmStackDerivedPullback, b, m, εP, φ, fdP, f, presentationCechMap, representedSmoothCech,
      RelativeDmCotangentPresentation.cotangentObject, relativeCotangentDescentObject.ofRingedTopos,
      dmEtaleCotangentComplex, ringedToposCotangentComplex, CategoryTheory.Functor.id_obj]
    with_reducible_and_instances exact hρ
  · with_reducible_and_instances exact hs
  intro z hz
  have hh := @chartNatural_zariski S hS chart.P chart.toTarget hP chart.smooth
    (hS.diagonal chart.P chart.toTarget) a locP Ω chart.U chart.i chart.isClosedImmersion model
  dsimp only [E, LP, RelativeDmCotangentPresentation.cotangentObject, relativeCotangentDescentObject.ofRingedTopos,
    dmEtaleCotangentComplex, ringedToposCotangentComplex, CategoryTheory.Functor.id_obj] at hh
  dsimp only [m, φ, RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmEtaleCotangentComplex, ringedToposCotangentComplex,
    CategoryTheory.Functor.id_obj] at hz
  with_reducible_and_instances
    have h1 := hh z hz
    have h2 := h1 hG δ hd T ρ hn
    exact h2 r hr ν hν
end HodgeAtoms.Stack
