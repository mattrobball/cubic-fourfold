module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- The localized cotangent cochain complex of any sheaf map has no
cohomology in positive degrees. -/
theorem cotangentCochainComplexOfSheafMap_isLE
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))] :
    DerivedCategory.IsLE
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) 0 := by
  rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff]
  intro i hi
  apply HomologicalComplex.ExactAt.of_isZero
  have hle : (cotangentCochainComplexOfSheafMap φ).IsStrictlyLE 0 := by
    unfold cotangentCochainComplexOfSheafMap
    infer_instance
  exact (cotangentCochainComplexOfSheafMap φ).isZero_of_isStrictlyLE 0 i hi

set_option backward.isDefEq.respectTransparency false in
/-- The chart square equation in the concrete total-pullback form
required by the ordinary projection: the derived square agrees on
the ambient counit followed by the augmentation, with ordinary map
given by the transported composite on differentials. -/
theorem chartProjection_lift_he
    {CU CP CB CPcech CS : Type w}
    [SmallCategory CU] [SmallCategory CP] [SmallCategory CB]
    [SmallCategory CPcech] [SmallCategory CS]
    {JU : GrothendieckTopology CU} {JP : GrothendieckTopology CP}
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS}
    [JU.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JP.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify JU AddCommGrpCat.{w}] [JU.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JP AddCommGrpCat.{w}] [JP.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JB AddCommGrpCat.{w}] [JB.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JPcech AddCommGrpCat.{w}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS AddCommGrpCat.{w}] [JS.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {RU : Sheaf JU CommRingCat.{w}} {RP : Sheaf JP CommRingCat.{w}}
    {RB : Sheaf JB CommRingCat.{w}} {RPcech : Sheaf JPcech CommRingCat.{w}}
    {RS : Sheaf JS CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RU))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RP))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (εP : Sheaf.RingedToposMorphism RP RPcech)
    (εB : Sheaf.RingedToposMorphism RU RB)
    (ηi : Sheaf.RingedToposMorphism RP RU)
    (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((Sheaf.ringedInverseImage fp.geometric).obj RPcech)))] :
    let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
    let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
    let gβ := ringedToposMorphismOfRingMap fp.structureMap
    let Fβ := Sheaf.modulePullback Bring RB gβ
    letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
    let LP := (unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{w} fdP)
    let pGeom : Sheaf.RingedToposMorphism RPcech Bring := ⟨fp.geometric, 𝟙 Bring⟩
    let pFact : Sheaf.RingedToposMorphism.Iso (pGeom.comp gβ) fp := ringedToposFactorizationIso fp
    let LPcech := ringedToposCotangentComplex.{w} fdP
    let adjP := (Sheaf.derivedPullbackDirectImageAdjunction.{w} RP RPcech εP).derivedAdj
    let Aring := (Sheaf.ringedInverseImage fp.geometric).obj
      ((Sheaf.ringedInverseImage fdP.geometric).obj RS)
    let Lα := cotangentCochainComplexOfSheafMap.{w} αB
    let Ω := (sheafDifferentialPair fdP.structureMap).1
    let Ω' := (sheafDifferentialPair αB).1
    let k := ringedToposCotangentMap.{w} fdP.structureMap αB pGeom (𝟙 Aring)
        (by rw [Category.comp_id, Category.id_comp])
    let a := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique fdP.structureMap).choose
    let b := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique αB).choose
    let Dg := Sheaf.ringedToposTotalLeftPullback Bring RB gβ
    let Du := Sheaf.ringedToposTotalLeftPullback RU RB εB
    let S := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf RB)) 0
    ∀ {G : SheafOfModules.{w} (ringCatSheaf RU)}
      (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj LP ≅
        (DerivedCategory.singleFunctor _ 0).obj G)
      (e : DerivedCategory.Q.obj ((Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj Lα) ≅
        S.obj ((Sheaf.modulePullback RU RB εB).obj G))
      (E : (Sheaf.modulePullback RPcech Bring pGeom).obj Ω ⟶ Ω')
      (t : Fβ.obj Ω' ⟶ (Sheaf.modulePullback RU RB εB).obj G),
      (Sheaf.ringedToposTotalLeftPullback RPcech Bring pGeom).map a ≫
        ringedToposSinglePullbackComparison pGeom 0 Ω ≫ (DerivedCategory.singleFunctor _ 0).map E =
        k ≫ b →
      Dg.map b ≫ ringedToposSinglePullbackComparison gβ 0 Ω' ≫ S.map t =
        (Sheaf.ringedToposPullbackCochainComparison Bring RB gβ).app Lα ≫ e.hom →
      ringedSquareToExtendedCotangent fp fdP εP εB ηi cmp ≫ e.hom =
        Du.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G →
      (ringedToposDerivedPullbackSquareIso εP εB ηi fp cmp).hom.app LP ≫
        (Sheaf.ringedToposTotalLeftPullback RPcech RB fp).map (adjP.counit.app LPcech ≫ a) ≫
        ringedToposSinglePullbackComparison fp 0 Ω ≫
        (DerivedCategory.singleFunctor _ 0).map ((Sheaf.modulePullbackTwoIso pFact).inv.app Ω ≫
        (Sheaf.modulePullbackCompIso pGeom gβ).hom.app Ω ≫ Fβ.map E ≫ t) =
        (Sheaf.ringedToposTotalLeftPullback RU RB εB).map smooth.hom ≫
        ringedToposSinglePullbackComparison εB 0 G := by
  intro Bring αB gβ Fβ LP pGeom pFact LPcech adjP Aring Lα Ω Ω' k a b Dg _Du _S
    G smooth e E t hE ht he
  convert chartProjection_square fp fdP εP εB ηi cmp smooth e E t hE ht he using 1

set_option backward.isDefEq.respectTransparency false in
/-- The chart square, applied to the ambient augmentation and an
arbitrary sheaf map into `RP`, gives the ordinary projection for
that map. -/
theorem chartProjection_lift
    {CU CP CB CPcech CS : Type w}
    [SmallCategory CU] [SmallCategory CP] [SmallCategory CB]
    [SmallCategory CPcech] [SmallCategory CS]
    {JU : GrothendieckTopology CU} {JP : GrothendieckTopology CP}
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS}
    [JU.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JP.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify JU AddCommGrpCat.{w}] [JU.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JP AddCommGrpCat.{w}] [JP.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JB AddCommGrpCat.{w}] [JB.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JPcech AddCommGrpCat.{w}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS AddCommGrpCat.{w}] [JS.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {RU : Sheaf JU CommRingCat.{w}} {RP : Sheaf JP CommRingCat.{w}}
    {RB : Sheaf JB CommRingCat.{w}} {RPcech : Sheaf JPcech CommRingCat.{w}}
    {RS : Sheaf JS CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RU))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RP))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (εP : Sheaf.RingedToposMorphism RP RPcech)
    (εB : Sheaf.RingedToposMorphism RU RB)
    (ηi : Sheaf.RingedToposMorphism RP RU)
    (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf ((Sheaf.ringedInverseImage fp.geometric).obj RPcech)))] :
    let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
    let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
    let gβ := ringedToposMorphismOfRingMap fp.structureMap
    let Fβ := Sheaf.modulePullback Bring RB gβ
    letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
    let LP := (unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{w} fdP)
    let pGeom : Sheaf.RingedToposMorphism RPcech Bring := ⟨fp.geometric, 𝟙 Bring⟩
    let pFact : Sheaf.RingedToposMorphism.Iso (pGeom.comp gβ) fp := ringedToposFactorizationIso fp
    let LPcech := ringedToposCotangentComplex.{w} fdP
    let adjP := (Sheaf.derivedPullbackDirectImageAdjunction.{w} RP RPcech εP).derivedAdj
    let Aring := (Sheaf.ringedInverseImage fp.geometric).obj
      ((Sheaf.ringedInverseImage fdP.geometric).obj RS)
    let Lα := cotangentCochainComplexOfSheafMap.{w} αB
    let Ω := (sheafDifferentialPair fdP.structureMap).1
    let Ω' := (sheafDifferentialPair αB).1
    let k := ringedToposCotangentMap.{w} fdP.structureMap αB pGeom (𝟙 Aring)
        (by rw [Category.comp_id, Category.id_comp])
    let a := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique fdP.structureMap).choose
    let b := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique αB).choose
    let Dg := Sheaf.ringedToposTotalLeftPullback Bring RB gβ
    let _Dp := Sheaf.ringedToposTotalLeftPullback RPcech RB fp
    let Du := Sheaf.ringedToposTotalLeftPullback RU RB εB
    let S := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf RB)) 0
    let DεP := Sheaf.ringedToposTotalLeftPullback RP RPcech εP
    ∀ {G : SheafOfModules.{w} (ringCatSheaf RU)}
      (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj LP ≅
        (DerivedCategory.singleFunctor _ 0).obj G)
      (e : DerivedCategory.Q.obj ((Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj Lα) ≅
        S.obj ((Sheaf.modulePullback RU RB εB).obj G))
      (E : (Sheaf.modulePullback RPcech Bring pGeom).obj Ω ⟶ Ω')
      (t : Fβ.obj Ω' ⟶ (Sheaf.modulePullback RU RB εB).obj G),
      (Sheaf.ringedToposTotalLeftPullback RPcech Bring pGeom).map a ≫
        ringedToposSinglePullbackComparison pGeom 0 Ω ≫ (DerivedCategory.singleFunctor _ 0).map E =
        k ≫ b →
      Dg.map b ≫ ringedToposSinglePullbackComparison gβ 0 Ω' ≫ S.map t =
        (Sheaf.ringedToposPullbackCochainComparison Bring RB gβ).app Lα ≫ e.hom →
      ringedSquareToExtendedCotangent fp fdP εP εB ηi cmp ≫ e.hom =
        Du.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G →
      ∀ {T : Sheaf JP CommRingCat.{w}} (φ : T ⟶ RP)
        (m : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ) ⟶ LP)
        (μ : (Sheaf.modulePullback RP RU ηi).obj
            ((DerivedCategory.homologyFunctor _ 0).obj LP) ⟶ G)
        (B : (Sheaf.modulePullback RP RPcech εP).obj (sheafDifferentialPair φ).1 ⟶ Ω),
        isChartSmoothEnd ηi LP G μ smooth →
        DεP.map (DerivedCategory.Q.map
            (cotangentDegreeZeroAugmentation_existsUnique φ).choose) ≫
            ringedToposSinglePullbackComparison εP 0 (sheafDifferentialPair φ).1 ≫
            (DerivedCategory.singleFunctor _ 0).map B =
          DεP.map m ≫ adjP.counit.app LPcech ≫ a →
        ∃ z : (sheafDifferentialPair φ).1 ⟶
            (DerivedCategory.homologyFunctor _ 0).obj LP,
          ((DerivedCategory.homologyFunctor _ 0).map
              (DerivedCategory.Q.map
                (cotangentDegreeZeroAugmentation_existsUnique φ).choose) ≫
            (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app
              (sheafDifferentialPair φ).1) ≫ z =
              (DerivedCategory.homologyFunctor _ 0).map m ∧
          (Sheaf.modulePullbackCompIso ηi εB).inv.app (sheafDifferentialPair φ).1 ≫
              (Sheaf.modulePullbackTwoIso cmp).inv.app (sheafDifferentialPair φ).1 ≫
              (Sheaf.modulePullbackCompIso εP fp).hom.app (sheafDifferentialPair φ).1 ≫
              (Sheaf.modulePullback RPcech RB fp).map B ≫
              ((Sheaf.modulePullbackTwoIso pFact).inv.app Ω ≫
                (Sheaf.modulePullbackCompIso pGeom gβ).hom.app Ω ≫ Fβ.map E ≫ t) =
            (Sheaf.modulePullback RU RB εB).map
              ((Sheaf.modulePullback RP RU ηi).map z ≫ μ) := by
  intro Bring αB gβ Fβ LP pGeom pFact LPcech adjP Aring Lα Ω Ω' k a b Dg _Dp Du S DεP
    G smooth e E t hE ht he T φ m μ B hs hb
  have result := chartProjection_lift_he fp fdP εP εB ηi cmp smooth e E t hE ht he
  apply chartProjection_ordinary εP εB ηi fp cmp
  · exact cotangentCochainComplexOfSheafMap_isLE φ
  · exact (cotangentDegreeZeroAugmentation_existsUnique φ).choose_spec.2.1
  · exact hs
  · exact hb
  · convert result using 1
end HodgeAtoms.Stack
