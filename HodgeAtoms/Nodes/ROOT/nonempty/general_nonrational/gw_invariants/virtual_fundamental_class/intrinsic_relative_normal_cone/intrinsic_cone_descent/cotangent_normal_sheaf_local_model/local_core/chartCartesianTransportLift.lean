module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCartesianTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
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
/-- A chart model on generators can be realized after replacing the
ambient presentation and transporting its smooth comparison. -/
theorem chartCartesianModel_transportLift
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
  SheafOfModules.isQuasicoherent (ringCatSheaf (EtaleRing chart.U)) M →
  SheafOfModules.isQuasicoherent (ringCatSheaf (EtaleRing chart.U)) G →
  ∀ (P' : RelativeDmCotangentPresentation chart.toTarget),
  let i := dmCotangentIdentitySquareIso hP hS chart.toTarget P P'
  let smooth' := ((dmStackDerivedPullback (schemeStackMap chart.i) hP hU).mapIso i.symm) ≪≫ smooth
  let sqCell := chart.overTarget ≪≫ (Bicategory.rightUnitor
    (a := (schemeStack chart.U).toSchPseudofunctor) (b := S.toSchPseudofunctor)
    (chart.toSource.vcomp p)).symm
  ∃ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (Pmap : RelativeDmCotangentPresentationMap P' B (schemeStackMap chart.i)
      (𝟙 S.toSchPseudofunctor) sqCell)
    (c : U.cotangentObject hU hS ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d))),
    chartCochainAt hS chart hU hP P' U I d smooth' closed c B Pmap := by
  let := chart.isClosedImmersion
  intro ηi LP H μ hs Z k hZ Aabs hterm ecell φ m Ω γ hsection hM hG P' i smooth' sqCell
  obtain ⟨B, J, hB, hb, he, hcJ⟩ := relativeDmCotangentCartesianBaseLift
    (f' := chart.toSource.vcomp p) P' chart.i sqCell
  exact ⟨B, J, chartCartesianModel_transport hS chart hU hP P U I d rU smooth closed hc μ hs
    hsection P' B hB J hb he hcJ hM hG⟩

end HodgeAtoms.Stack.CotangentLocal
