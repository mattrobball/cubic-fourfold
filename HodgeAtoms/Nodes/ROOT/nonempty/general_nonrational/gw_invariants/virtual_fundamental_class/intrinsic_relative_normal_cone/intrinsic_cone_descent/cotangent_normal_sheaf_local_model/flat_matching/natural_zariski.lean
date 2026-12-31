module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_model_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.chart_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.natural_conormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_evaluation
public noncomputable section
open HodgeAtoms.Stack.CotangentLocal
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
theorem chartNatural_zariski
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
    let E := H.obj L
    let N := (Scheme.Modules.pullback i).obj Ω
    let EU := SheafOfModules.{1} (ringCatSheaf (EtaleRing U))
    ∀ (hG : N.IsQuasicoherent),
    let V : QuasicoherentSheaf U := ⟨N, hG⟩
    ∀ (δ : i.conormal ⟶ V),
    IsSmoothChartConormalDifferential hS p hP a i Ω model δ.hom →
    ∀ (T : QuasicoherentSheaf U ⥤ EU)
      (ρ : ∀ L : QuasicoherentSheaf U, uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
        schemeEtaleZariskiModulePresheaf U (T.obj L)),
    IsNaturalZariskiModel U T ρ →
    let conormalIso := i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} U.ringCatSheaf.obj i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      ∀ (m : uliftModulePresheaf.{1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf U (T.obj i.conormal)),
    HEq m.hom (conormalLift ≫ (ρ i.conormal).hom) →
    let M := T.obj i.conormal
    let G := T.obj V
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    ∀ (μ : (modulePullback _ _ g).obj E ⟶ G),
    isChartModulePullbackMap i Ω E G model (ρ V) μ →
    ∀ (W : P.Opens) (x : Γ(i.ker.sheaf,W)),
    let Y := OpenAt U (i ⁻¹ᵁ W)
    let q := (exists_chartPullbackPoint i W).choose
    (μ.val.app (op Y)).hom (modulePullbackPointValue g E q
      ((z.val.app (op (OpenAt P W))).hom ((sheafDifferentialPair φ.structureMap).2.d
        (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
          (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.app W x)))))) =
    ((T.map δ).val.app (op Y)).hom
      (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
        (m.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))) := by
  intro A L model
  let : P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  intro Ωabs Z f_abs hZ hZalg aZ Aabs Labs hterm ecell desc ι presIso μet φ B H γ z hz E N EU hG V δ hd T ρ hn
    conormalIso conormalLift m hm M G g μ hμ W x Y q
  have hx := chartAbsolute_section hS p hP hp a Ω model z hz W (i.ker.sheafι.app W x)
  have hdv := chartSmoothLaw_factor hS p hP smooth hp a Ω i model δ.hom hd
  have h := chartNatural_conormal_value (R := .of (ULift.{0} ℤ)) i Ω E model
    (smoothChartAbsoluteMap hS p hP hp a Ω model) hG δ hdv T ρ hn m hm μ hμ W x
  with_reducible_and_instances
    exact (congrArg (fun y => (μ.val.app (op Y)).hom (modulePullbackPointValue g E q y)) hx.symm).trans h
end HodgeAtoms.Stack
