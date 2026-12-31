module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_cochain
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedSquareToExtendedCotangent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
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
open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- On a chart square the Zariski calculation of the ordinary
differential gives simultaneous normalized smooth and closed endpoints. -/
theorem hasRingedConormalEndpoints_of_sections {U P : Scheme.{u}} (i : U ⟶ P)
    {CB CPcech CS : Type (u+1)} [SmallCategory CB] [SmallCategory CPcech] [SmallCategory CS]
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS}
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify JB AddCommGrpCat.{u+1}] [JB.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasWeakSheafify JPcech AddCommGrpCat.{u+1}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasWeakSheafify JS AddCommGrpCat.{u+1}] [JS.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {RB : Sheaf JB CommRingCat.{u+1}} {RPcech : Sheaf JPcech CommRingCat.{u+1}}
    {RS : Sheaf JS CommRingCat.{u+1}}
    [loc : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))]
    [locP : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf RB))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (εP : Sheaf.RingedToposMorphism (EtaleRing P) RPcech)
    (εB : Sheaf.RingedToposMorphism (EtaleRing U) RB) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let ηi := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let RU := EtaleRing U
    let RP := EtaleRing P
    let EU := SheafOfModules.{u+1} (ringCatSheaf RU)
    let τ := DerivedCategory.TStructure.t (C := EU)
    ∀ (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    {M G : EU} (d : M ⟶ G)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (closed : (τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
      ((DerivedCategory.singleFunctor EU 0).obj M)⟦(1 : ℤ)⟧)
    (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj
        ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{u+1} fdP)) ≅
      (DerivedCategory.singleFunctor _ 0).obj G),
    isChartConormalEnd i I M rU closed → Sheaf.IsLocallySurjective fp.structureMap →
    IsIso ((Sheaf.derivedPullbackDirectImageAdjunction.{u+1} RP RPcech εP).derivedAdj.counit.app
      (ringedToposCotangentComplex.{u+1} fdP)) →
    IsIso (ringedToposCotangentBaseChange ηi fp εP εB (ringedToposIsoSymm cmp)) →
    IsIso (ringedToposSinglePullbackComparison εB 0 G) →
    let cU := (τ.truncGE (-1)).mapIso (@schemeCotangentPresentationIso U P i I loc) ≪≫ closed
  let ModB := SheafOfModules.{u+1} (ringCatSheaf RB)
  let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
  let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
  let βB := fp.structureMap
  let ModBring := SheafOfModules.{u+1} (ringCatSheaf Bring)
  letI := derivedSheafLocallySmall (ringCatSheaf Bring)
  letI : HasDerivedCategory.{u+1} ModBring :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso ModBring (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModBring))
  let toX := ringedSquareToExtendedCotangent.{u+1} fp fdP εP εB ηi cmp
  let gβ := ringedToposMorphismOfRingMap βB
  let Fβ := Sheaf.modulePullback Bring RB gβ
  letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
  let X := (Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap.{u+1} αB)
  let pullB := Sheaf.modulePullback RU RB εB
  let pullLeftB := Sheaf.ringedToposTotalLeftPullback RU RB εB
  let a := Sheaf.RingedToposMorphism.squareBaseRingMap ηi fp εP εB (ringedToposIsoSymm cmp)
  (∀ e : DerivedCategory.Q.obj X ≅ (DerivedCategory.singleFunctor ModB 0).obj (pullB.obj G),
    toX ≫ e.hom = pullLeftB.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G →
    ChartConormalSectionTest i αB βB εB a.1 rU d e) →
  HasRingedConormalEndpoints fp fdP εP εB ηi cmp d smooth cU := by
  intro hP hU ηi RU RP EU τ cmp M G d rU I closed smooth hc hs hε hbc hG cU ModB Bring αB βB ModBring
  let := derivedSheafLocallySmall (ringCatSheaf Bring)
  let : HasDerivedCategory.{u+1} ModBring :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso ModBring (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModBring))
  intro toX gβ Fβ
  let : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
  intro X pullB pullLeftB a test
  have hi : IsIso toX := isIso_ringedSquareToExtendedCotangent fp fdP εP εB ηi cmp hε
  let e := (asIso toX).symm ≪≫ pullLeftB.mapIso smooth ≪≫ asIso (ringedToposSinglePullbackComparison εB 0 G)
  have he : toX ≫ e.hom = pullLeftB.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G := by
    simp [e]
  have hb := ringedToposCotangentBaseChange_def ηi fp εP εB (ringedToposIsoSymm cmp)
  rw [hb] at hbc
  with_reducible have ht := test e he
  have h := @chartConormalComparison_of_sections _ _ i _ _ _ _ _ _ _ _ _ αB βB εB loc _ _
    a.1 M G rU d a.2 hbc I closed hc hs e ht
  obtain ⟨p,k,b,hp,hb',hclosed,c,hc'⟩ := h
  delta HasRingedConormalEndpoints
  with_reducible refine ⟨p,k,b,c,?_,hb',?_,hc'⟩
  · rw [hp]
    exact he
  · rw [hb]
    rw [conormalTruncationMap_def] at hclosed
    exact hclosed
end HodgeAtoms.Stack
