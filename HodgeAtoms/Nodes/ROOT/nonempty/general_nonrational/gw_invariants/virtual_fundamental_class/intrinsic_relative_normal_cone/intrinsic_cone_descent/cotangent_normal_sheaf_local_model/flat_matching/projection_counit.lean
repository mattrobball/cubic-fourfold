module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.square_test.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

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
set_option backward.isDefEq.respectTransparency false in
theorem chartProjectionTest_of_counit {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    {CB CPcech CS : Type (u+1)} [SmallCategory CB] [SmallCategory CPcech] [SmallCategory CS]
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS}
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify JB AddCommGrpCat.{u+1}] [JB.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify JPcech AddCommGrpCat.{u+1}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify JS AddCommGrpCat.{u+1}] [JS.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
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
    ∀ (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    {M G : EU} (d : M ⟶ G)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M),
    let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
    let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
    let LPcech := ringedToposCotangentComplex.{u+1} fdP
    let LP := (unboundedTotalDirectImage εP).obj LPcech
    let adjP := (Sheaf.derivedPullbackDirectImageAdjunction.{u+1} RP RPcech εP).derivedAdj
    let Ω := (sheafDifferentialPair fdP.structureMap).1
    let a := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique fdP.structureMap).choose
    let Dp := ringedToposTotalLeftPullback RPcech RB fp
    let Du := ringedToposTotalLeftPullback RU RB εB
    let S := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf RB)) 0
    ∀
      (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj LP ≅
        (DerivedCategory.singleFunctor _ 0).obj G)
      {CT : Type (u+1)} [SmallCategory CT] {JT : GrothendieckTopology CT}
      {RT : Sheaf JT CommRingCat.{u+1}}
      (φ : RingedToposMorphism RT RP)
      (m : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ.structureMap) ⟶ LP)
      (μ : (modulePullback RP RU ηi).obj ((DerivedCategory.homologyFunctor _ 0).obj LP) ⟶ G)
      (ρ : RingedToposMorphism RT RS)
      (δ : RingedToposMorphism.Iso (φ.comp εP) (ρ.comp fdP)),
      (adjP.homEquiv _ LPcech).symm m =
        ringedToposCotangentBaseChange.{u+1} φ fdP ρ εP δ →
      isChartSmoothEnd ηi LP G μ smooth →
      let B := (sheafDifferentialPair φ.structureMap).1
      let H := DerivedCategory.homologyFunctor (SheafOfModules.{u+1} (ringCatSheaf RP)) 0
      let γ := H.map (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app B
      (∀ z : B ⟶ H.obj LP, γ ≫ z = H.map m →
      ∀ (W : P.Opens) (x : Γ(i.ker.sheaf,W)),
      let Y := OpenAt U (i ⁻¹ᵁ W)
      let q := (exists_chartPullbackPoint i W).choose
      (μ.val.app (op Y)).hom (modulePullbackPointValue ηi (H.obj LP) q
        ((z.val.app (op (OpenAt P W))).hom ((sheafDifferentialPair φ.structureMap).2.d
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.app W x)))))) =
      (d.val.app (op Y)).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
          (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x))))) →
      ChartProjectionTest i fp fdP εP εB cmp d rU smooth := by
  intro hP hU ηi RU RP EU cmp M G d rU Bring αB LPcech LP adjP Ω a Dp Du S
    smooth CT _ JT RT φ m μ ρ δ hm hs B H γ hsection
  rw [Adjunction.homEquiv_counit, ringedToposCotangentBaseChange_def] at hm
  let base := RingedToposMorphism.squareBaseRingMap φ fdP ρ εP δ
  refine (ChartProjectionTest_iff i fp fdP εP εB cmp d rU smooth).mpr ?_
  intro N flatB flatC ψ L t u₀ he w hw W x Y p Z q
  obtain ⟨z,hz,h⟩ := chartProjection_evaluation fp fdP εP εB ηi cmp smooth φ.structureMap
    (cotangentCochainComplexOfSheafMap_isLE _) m μ base.1 base.2 hm hs ψ L t u₀ he hw
  exact (h (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
    (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x))) p q).trans
      (congrArg (modulePullbackPointValue εB G q) (hsection z hz W x))
end HodgeAtoms.Stack
