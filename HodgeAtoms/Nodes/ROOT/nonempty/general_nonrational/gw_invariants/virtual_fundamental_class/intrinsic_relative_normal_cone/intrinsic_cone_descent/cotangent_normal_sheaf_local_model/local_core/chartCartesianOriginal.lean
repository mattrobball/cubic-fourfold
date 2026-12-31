module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCartesianGenerators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.natural_zariski
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal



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

set_option backward.isDefEq.respectTransparency false in
theorem chartCartesianOriginal_value {R : CommRingCat.{0}} {U P : Scheme.{0}} [P.Over (Spec R)]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (E : SheafOfModules.{1} (ringCatSheaf (EtaleRing P)))
    (model : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P E)
    (t : P.relativeDifferentials R ⟶ Ω) :
    let N := (Scheme.Modules.pullback i).obj Ω
    let EU := SheafOfModules.{1} (ringCatSheaf (EtaleRing U))
    ∀ (hG : N.IsQuasicoherent),
    let V : QuasicoherentSheaf U := ⟨N, hG⟩
    ∀ (δ : i.conormal ⟶ V),
    δ.hom = (existsOrdinaryConormalDifferential (R := R) i).exists.choose ≫ (Scheme.Modules.pullback i).map t →
    ∀ (M G : EU) (d₀ : M ⟶ G)
      (m : uliftModulePresheaf.{1} U.ringCatSheaf.obj
          ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
      (rG : uliftModulePresheaf.{1} U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf U G),
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    ∀ (μ : (modulePullback _ _ g).obj E ⟶ G),
    isChartModulePullbackMap i Ω E G model rG μ →
    (∀ (A : U.Opens) (w : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf,A)),
      (d₀.val.app (op (OpenAt U A))).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U M A) (m.hom.app (op A) (ULift.up w))) =
      cast (etaleZariskiDirectImage_obj_eq_top U G A)
        (rG.hom.app (op A) (ULift.up ((δ.hom.val.app (op A)).hom
          ((i.conormalObjIsoPullbackKer.inv.val.app (op A)).hom w))))) →
    ∀ (W : P.Opens) (x : Γ(i.ker.sheaf,W)),
    let Y := OpenAt U (i ⁻¹ᵁ W)
    let q := (exists_chartPullbackPoint i W).choose
    let y := t.app W ((P.universalDerivation R).d (i.ker.sheafι.app W x))
    let _d := (existsOrdinaryConormalDifferential (R := R) i).exists.choose ≫ (Scheme.Modules.pullback i).map t
    (μ.val.app (op Y)).hom (modulePullbackPointValue g E q
      (cast (etaleZariskiDirectImage_obj_eq_top P E W) (model.hom.app (op W) (ULift.up y)))) =
    (d₀.val.app (op Y)).hom
      (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
        (m.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))) := by
  intro N EU hG V δ hd M G d₀ m rG g μ hμ hs W x Y q y d
  have hL := chartPullbackPoint_model_canonical i Ω E G model rG μ hμ W y
  let A := i ⁻¹ᵁ W
  let s := i.pullbackSections i.ker.sheaf W x
  let a := (i.conormalObjIsoPullbackKer.inv.val.app (op A)).hom s
  have hsec : Scheme.Modules.Hom.app (i.conormalObjIsoPullbackKer.inv ≫ d) (i ⁻¹ᵁ W)
        (i.pullbackSections i.ker.sheaf W x) =
      i.pullbackSections Ω W y := by
    dsimp only [d, y]
    simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
    rw [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
      ordinaryConormalDifferential_app_pullbackSections (R := R) i W x]
    exact Scheme.Hom.pullbackSections_naturality i (P.relativeDifferentials R) W t
      ((P.universalDerivation R).d (i.ker.sheafι.app W x))
  have hsecv : ((i.conormalObjIsoPullbackKer.inv ≫ d).val.app (op (i ⁻¹ᵁ W))).hom
        (i.pullbackSections i.ker.sheaf W x) =
      i.pullbackSections Ω W y := hsec
  have hda : (δ.hom.val.app (op A)).hom a = i.pullbackSections Ω W y := by
    rw [hd]
    exact hsecv
  have ha := congrArg (fun s => cast (etaleZariskiDirectImage_obj_eq_top U G A)
    (rG.hom.app (op A) (ULift.up s))) hda
  exact hL.trans (ha.symm.trans (hs A s).symm)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- The generator equation uses only the value of the differential on sections. -/
theorem chartCartesianOriginal_sections
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    {M G : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))}
    (d : M ⟶ G)
    (rU : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U M) :
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
  letI := chart.isClosedImmersion
  let ηi := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
  let LP := P.cotangentObject hP hS
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.P))) 0
  ∀ (μ : (modulePullback _ _ ηi).obj (H.obj LP) ⟶ G),
  ∀ (Ω₀ : chart.P.Modules)
    (model : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω₀.val ≅
      schemeEtaleZariskiModulePresheaf chart.P (H.obj LP))
    (hG : ((Scheme.Modules.pullback chart.i).obj Ω₀).IsQuasicoherent)
    (δ : chart.i.conormal ⟶ (⟨_, hG⟩ : QuasicoherentSheaf chart.U))
    (rG : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj Ω₀).val ≅ schemeEtaleZariskiModulePresheaf chart.U G),
  IsSmoothChartConormalDifferential hS chart.toTarget hP a chart.i Ω₀ model δ.hom →
  isChartModulePullbackMap chart.i Ω₀ (H.obj LP) G model rG μ →
  (∀ (A : chart.U.Opens) (w : Γ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf,A)),
    (d.val.app (op (OpenAt chart.U A))).hom
      (cast (etaleZariskiDirectImage_obj_eq_top chart.U M A) (rU.hom.app (op A) (ULift.up w))) =
    cast (etaleZariskiDirectImage_obj_eq_top chart.U G A)
      (rG.hom.app (op A) (ULift.up ((δ.hom.val.app (op A)).hom
        ((chart.i.conormalObjIsoPullbackKer.inv.val.app (op A)).hom w))))) →
  let Z := Spec (.of (ULift.{0} ℤ))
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
  ∀ z : Ω ⟶ H.obj LP, γ ≫ z = H.map m →
  ∀ (W : chart.P.Opens) (x : Γ(chart.i.ker.sheaf,W)),
  let Y := OpenAt chart.U (chart.i ⁻¹ᵁ W)
  let q := (exists_chartPullbackPoint chart.i W).choose
  (μ.val.app (op Y)).hom (modulePullbackPointValue ηi (H.obj LP) q
    ((z.val.app (op (OpenAt chart.P W))).hom ((sheafDifferentialPair φ.structureMap).2.d
      (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism chart.P)).hom.app
        (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (chart.i.ker.sheafι.app W x)))))) =
  (d.val.app (op Y)).hom
    (cast (etaleZariskiDirectImage_obj_eq_top chart.U M (chart.i ⁻¹ᵁ W))
      (rU.hom.app (op (chart.i ⁻¹ᵁ W)) (ULift.up (chart.i.pullbackSections chart.i.ker.sheaf W x)))) := by
  have := chart.isClosedImmersion
  with_reducible_and_instances refine fun μ Ω₀ model hG δ rG hd hμ hs z hz W x => ?_
  let : chart.P.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from chart.P⟩
  have hp := hS.diagonal chart.P chart.toTarget
  let ηi := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
  let E := (DerivedCategory.homologyFunctor _ 0).obj
    ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a).cotangentObject hP hS)
  let Y := OpenAt chart.U (chart.i ⁻¹ᵁ W)
  let q := (exists_chartPullbackPoint chart.i W).choose
  have hx := chartAbsolute_section hS chart.toTarget hP hp a Ω₀ model z hz W (chart.i.ker.sheafι.app W x)
  have hdv := chartSmoothLaw_factor hS chart.toTarget hP chart.smooth hp a Ω₀ chart.i model δ.hom hd
  have h := chartCartesianOriginal_value (R := .of (ULift.{0} ℤ)) chart.i Ω₀ E model
    (smoothChartAbsoluteMap hS chart.toTarget hP hp a Ω₀ model) hG δ hdv M G d rU rG μ hμ hs W x
  with_reducible_and_instances
    exact (congrArg (fun y => (μ.val.app (op Y)).hom (modulePullbackPointValue ηi E q y))
      hx.symm).trans h
end HodgeAtoms.Stack.CotangentLocal
