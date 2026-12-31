module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainRefinement.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCartesianOriginal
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

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
/-- The native conormal section identity and normalized endpoints make
the same intrinsic map available on Cartesian and refined presentations. -/
theorem chartCochainModel_refine
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (a : SmoothAtlas S.toSchPseudofunctor)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))]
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
  ∀ (smooth : (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj (P.cotangentObject hP hS) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (_hc : isChartConormalEnd chart.i I M rU closed),
  ∀ (μ : (modulePullback _ _ ηi).obj (H.obj LP) ⟶ G),
  isChartSmoothEnd ηi LP G μ smooth →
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
  SheafOfModules.isQuasicoherent (ringCatSheaf (EtaleRing chart.U)) M →
  SheafOfModules.isQuasicoherent (ringCatSheaf (EtaleRing chart.U)) G →
  ∀ χ : U.cotangentObject hU hS ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)),
  isChartConormalCochainModel hS chart hU hP P U I d smooth closed χ →
  let sqCell := chart.overTarget ≪≫ (Bicategory.rightUnitor
    (a := (schemeStack chart.U).toSchPseudofunctor) (b := S.toSchPseudofunctor)
    (chart.toSource.vcomp p)).symm
  (∃ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (J : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i)
      (𝟙 S.toSchPseudofunctor) sqCell),
    IsIso J.baseMap ∧
    IsTwoCartesian B.source.map (schemeStackMap J.sourceMap) (schemeStackMap chart.i) P.source.map ∧
    chartCochainAt hS chart hU hP P U I d smooth closed χ B J) ∧
  ∀ (C : RelativeDmCotangentPresentation chart.toTarget),
    Nonempty (RelativeDmCotangentPresentationMap P C
      (𝟙 (schemeStack chart.P).toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := (schemeStack chart.P).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) chart.toTarget) ≪≫
       (Bicategory.rightUnitor (a := (schemeStack chart.P).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) chart.toTarget).symm)) →
    let i := dmCotangentIdentitySquareIso hP hS chart.toTarget P C
    let sm := ((dmStackDerivedPullback (schemeStackMap chart.i) hP hU).mapIso i.symm) ≪≫ smooth
    ∃ (D : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
      (J : RelativeDmCotangentPresentationMap C D (schemeStackMap chart.i)
        (𝟙 S.toSchPseudofunctor) sqCell),
      chartCochainAt hS chart hU hP C U I d sm closed χ D J := by
  intro P ηi LP H smooth closed hc μ hs Ω₀ model hG δ rG hd hμ hδ hM hG' χ hχ
  have hsec := chartCartesianOriginal_sections hS chart hU hP a d rU μ Ω₀ model hG δ rG hd hμ hδ
  exact chartCochainAt_refine hS chart hU hP P U I d smooth closed χ hχ
    (chartCartesianModel_lift hS chart hU hP P U I d rU smooth closed hc μ hs hsec hM hG')
    (chartCartesianModel_transportLift hS chart hU hP P U I d rU smooth closed hc μ hs hsec hM hG')

end HodgeAtoms.Stack.CotangentLocal
