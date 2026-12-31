module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_factor
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- The projection equation on the extended cotangent complex gives a
square on the ambient augmentation with explicit ordinary projection. -/
theorem chartProjection_square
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
    let Dp := Sheaf.ringedToposTotalLeftPullback RPcech RB fp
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
        Dp.map (adjP.counit.app LPcech ≫ a) ≫ ringedToposSinglePullbackComparison fp 0 Ω ≫
        S.map ((Sheaf.modulePullbackTwoIso pFact).inv.app Ω ≫
          (Sheaf.modulePullbackCompIso pGeom gβ).hom.app Ω ≫ Fβ.map E ≫ t) =
        Du.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G := by
  intro Bring αB gβ Fβ LP pGeom pFact LPcech adjP Aring Lα Ω Ω' k a b Dg Dp Du S G smooth e E t hE ht he
  let hFp := Sheaf.modulePullback_preserves_kflat_and_quasi_iso RPcech RB fp
  let := hFp.choose
  let := hFp.choose_spec.2
  let hPg := Sheaf.modulePullback_preserves_kflat_and_quasi_iso RPcech Bring pGeom
  let := hPg.choose
  let := hPg.choose_spec.2
  let hGb := Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ
  let := hGb.choose
  let := hGb.choose_spec.2
  let hPgGb := Sheaf.modulePullback_preserves_kflat_and_quasi_iso RPcech RB (pGeom.comp gβ)
  let := hPgGb.choose
  let := hPgGb.choose_spec.2
  have h := chartProjection_factor pGeom gβ fp pFact 0 a b k E t _ hE ht
  rw [Dp.map_comp, Category.assoc, ← h, ← he]
  unfold ringedSquareToExtendedCotangent
  dsimp only
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack
