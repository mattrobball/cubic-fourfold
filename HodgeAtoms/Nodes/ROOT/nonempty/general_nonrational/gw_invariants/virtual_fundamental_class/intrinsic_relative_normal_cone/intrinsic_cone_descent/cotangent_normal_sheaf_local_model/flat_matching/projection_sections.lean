module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.square_test.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_sections.api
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
theorem chartProjection_sections {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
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
      {T : Sheaf (etaleTopology (schemeStack P).toSchPseudofunctor) CommRingCat.{u+1}} (φ : T ⟶ RP) (_hx : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)).IsLE 0)
      (m : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ) ⟶ LP)
      (μ : (modulePullback RP RU ηi).obj ((DerivedCategory.homologyFunctor _ 0).obj LP) ⟶ G)
      (baseMap : (ringedInverseImage εP.geometric).obj T ⟶ (ringedInverseImage fdP.geometric).obj RS)
      (hbase : (ringedInverseImage εP.geometric).map φ ≫ εP.structureMap = baseMap ≫ fdP.structureMap),
      (ringedToposTotalLeftPullback RP RPcech εP).map m ≫ adjP.counit.app LPcech =
        ringedToposCotangentMap φ fdP.structureMap εP baseMap hbase →
      isChartSmoothEnd ηi LP G μ smooth →
      let B := (sheafDifferentialPair φ).1
      let H := DerivedCategory.homologyFunctor (SheafOfModules.{u+1} (ringCatSheaf RP)) 0
      let γ := H.map (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app B
      (∀ z : B ⟶ H.obj LP, γ ≫ z = H.map m →
      ∀ (W : P.Opens) (x : Γ(i.ker.sheaf,W)),
      let Y := OpenAt U (i ⁻¹ᵁ W)
      let q := (exists_chartPullbackPoint i W).choose
      (μ.val.app (op Y)).hom (modulePullbackPointValue ηi (H.obj LP) q
        ((z.val.app (op (OpenAt P W))).hom ((sheafDifferentialPair φ).2.d
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.app W x)))))) =
      (d.val.app (op Y)).hom
        (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
          (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x))))) →
      let N := (modulePullback RU RB εB).obj G
      let flatB := SheafOfModules.toSheaf (ringCatSheaf Bring) ⋙ sheafCompose JB (forget AddCommGrpCat.{u+1})
      let flatC := SheafOfModules.toSheaf (ringCatSheaf RB) ⋙ sheafCompose JB (forget AddCommGrpCat.{u+1})
      ∀ (ψ : (modulePullback RPcech RB fp).obj Ω ⟶ N)
        (L : SheafOfModules.{u+1} (ringCatSheaf Bring))
        (t : (sheafDifferentialPair αB).1 ⟶ L) (u₀ : flatB.obj L ⟶ flatC.obj N),
      (ringedToposDerivedPullbackSquareIso εP εB ηi fp cmp).hom.app LP ≫
        Dp.map (adjP.counit.app LPcech ≫ a) ≫ ringedToposSinglePullbackComparison fp 0 Ω ≫
        S.map ψ = Du.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G →
      let w (Z : CB) (x : Bring.obj.obj (op Z)) : N.val.obj (op Z) :=
        u₀.hom.app (op Z) (t.val.app (op Z) ((sheafDifferentialPair αB).2.d x))
      (∀ (U : CPcech) (W : CB)
        (q : (fp.geometric.L.obj ((presheafToSheaf JPcech (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W))
        (y : RPcech.obj.obj (op U)),
        (ψ.val.app (op W)).hom (modulePullbackPointValue fp _ q ((sheafDifferentialPair fdP.structureMap).2.d y)) =
          w W (cotangentPulledBackRingSections fp.geometric (𝟙 _) q y)) →
      ∀ (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)),
      let Y := OpenAt U (i ⁻¹ᵁ W)
      let p := (exists_chartPullbackPoint i W).choose
      ∀ (Z : CB)
      (q : (εB.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack U).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj Y))).obj.obj (op Z)),
      w Z (cotangentPulledBackRingSections εB.geometric
        (RingedToposMorphism.squareBaseRingMap ηi fp εP εB (ringedToposIsoSymm cmp)).1 q
        (cotangentPulledBackRingSections ηi.geometric (𝟙 _) p
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x))))) =
        modulePullbackPointValue εB G q ((d.val.app (op Y)).hom
          (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
            (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x))))) := by
  intro hP hU ηi RU RP EU cmp M G d rU Bring αB LPcech LP adjP Ω a Dp Du S
    smooth T φ hx m μ baseMap hbase hm hs B H γ hsection N flatB flatC ψ L t u₀ he w hw W x Y p Z q
  obtain ⟨z,hz,h⟩ := chartProjection_evaluation fp fdP εP εB ηi cmp smooth φ hx m μ
    baseMap hbase hm hs ψ L t u₀ he hw
  exact (h (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
    (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x))) p q).trans
      (congrArg (modulePullbackPointValue εB G q) (hsection z hz W x))
end HodgeAtoms.Stack
