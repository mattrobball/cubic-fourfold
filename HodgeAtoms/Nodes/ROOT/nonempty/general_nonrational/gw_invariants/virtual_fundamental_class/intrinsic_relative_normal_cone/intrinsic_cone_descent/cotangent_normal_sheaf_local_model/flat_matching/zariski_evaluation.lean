module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_model_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.chart_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.conormal_model_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.chart_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.chosen_conormal_differential_law
public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
theorem chartSmoothLaw_factor
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules) {U : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i] :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    ∀ (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj L)),
    ∀ (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω),
    IsSmoothChartConormalDifferential hS p hP a i Ω model d →
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    d = (existsOrdinaryConormalDifferential (R := ULift.{0} ℤ) i).exists.choose ≫
      (Scheme.Modules.pullback i).map (smoothChartAbsoluteMap hS p hP hp a Ω model) := by
  intro A L model d hd
  let d' := (conormalDifferentialOnSmoothCharts hS p hP smooth hp a i Ω model).choose
  have hd' := chosenConormalDifferential_law hS p hP smooth hp a i Ω model
  have eq : d = d' := by
    refine modules_hom_ext_of_smooth_base_change_charts p a i _ _ ?_
    intro R V eV v hv Q _ c hc j s er es
    obtain ⟨e₁,a₁,h₁⟩ := hd.chart_compatible R V eV v hv Q c hc j s er es
    obtain ⟨e₂,a₂,h₂⟩ := hd'.chart_compatible R V eV v hv Q c hc j s er es
    have he := lawHomUnique hS p hP a i Ω model R V eV v Q c j s er es d d' a₁ a₂ e₁ e₂ h₁ h₂
    have hcomp := h₁.conormal_comp
    rw [he] at hcomp
    refine (cancel_mono ((Scheme.Modules.pullbackComp (pullback.snd j i) i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback j i).w.symm).hom.app Ω ≫
      (Scheme.Modules.pullbackComp (pullback.fst j i) j).inv.app Ω ≫
      (Scheme.Modules.pullback (pullback.fst j i)).map e₂.hom)).mp ?_
    exact hcomp.trans h₂.conormal_comp.symm
  exact eq.trans (conormalDifferentialOnSmoothCharts_factor hS p hP smooth hp a i Ω model)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
theorem chartZariski_evaluation
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules) {U : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i] :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    ∀ (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj L)),
    letI : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    let _Ωabs := P.relativeDifferentials (ULift.{0} ℤ)
    let Z := Spec (.of (ULift.{0} ℤ))
    let f_abs := schemeStackMap (specULiftZIsTerminal.from P)
    let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
    let hZalg := hZ.isAlgebraicStack
    let aZ := hZalg.nonempty_smoothAtlas.some
    let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f_abs) hP hZalg aZ
    let Labs := Aabs.cotangentObject hP hZalg
    let hterm := (smoothChartAbsoluteDerivationTerminal p).choose
    let ecell := (smoothChartAbsoluteDerivationTerminal p).choose_spec.some
    let desc := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
      hP hP hZalg hS f_abs p (𝟙 _) hterm ecell Aabs A locP locP).val
    let ι := dmDerivedPullbackIdentityIso (schemeStack P) hP
    let presIso := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f_abs Aabs locP
    let μet := presIso.hom ≫ ι.inv.app Labs ≫ desc
    let φ := inducedEtaleRingedToposMorphism f_abs hZ hP
    let B := (sheafDifferentialPair φ.structureMap).1
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf (SmallRing P))) 0
    let γ := H.map (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app B
    ∀ (z : B ⟶ H.obj L), γ ≫ z = H.map μet →
    ∀ (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω),
    IsSmoothChartConormalDifferential hS p hP a i Ω model d →
    let E := H.obj L
    let N := (Scheme.Modules.pullback i).obj Ω
    let F := normalChartEtaleModule U
    let G := F.obj N
    let M := F.obj i.conormal.obj
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    ∀ (rU : uliftModulePresheaf.{1} U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf U G)
      (μ : (modulePullback _ _ g).obj E ⟶ G)
      (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M),
    isChartEtaleModuleComparison U N G rU (𝟙 G) →
    isChartModulePullbackMap i Ω E G model rU μ →
    isChartEtaleModuleComparison U _ M r (F.map i.conormalObjIsoPullbackKer.inv) →
    ∀ (W : P.Opens) (x : Γ(i.ker.sheaf,W)),
    let Y := OpenAt U (i ⁻¹ᵁ W)
    let q := (exists_chartPullbackPoint i W).choose
    (μ.val.app (op Y)).hom (modulePullbackPointValue g E q
      ((z.val.app (op (OpenAt P W))).hom ((sheafDifferentialPair φ.structureMap).2.d
        (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
          (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.app W x)))))) =
    ((F.map d).val.app (op Y)).hom
      (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
        (r.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))) := by
  intro A L model
  let : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  intro Ωabs Z f_abs hZ hZalg aZ Aabs Labs hterm ecell desc ι presIso μet φ B H γ z hz d hd E N F G M g
    rU μ r hN hm hr W x Y q
  have hx := chartAbsolute_section hS p hP hp a Ω model z hz W (i.ker.sheafι.app W x)
  have h := chartConormal_model_value (R := .of (ULift.{0} ℤ)) i Ω E model
    (smoothChartAbsoluteMap hS p hP hp a Ω model) rU μ r hN hm hr W x
  have hdv := chartSmoothLaw_factor hS p hP smooth hp a Ω i model d hd
  rw [hdv]
  with_reducible_and_instances
    exact (congrArg (fun y => (μ.val.app (op Y)).hom (modulePullbackPointValue g E q y)) hx.symm).trans h
end HodgeAtoms.Stack
