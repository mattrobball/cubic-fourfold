module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.differential_square
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

attribute [local instance] _root_.Child1

open CategoryTheory.Sheaf
/-- An extended cochain projection yields the derived square and the point formula for the same map. -/
theorem chartCochain_evaluation
    {CU CP CB CPcech CS : Type (u+1)}
    [SmallCategory CU] [SmallCategory CP] [SmallCategory CB]
    [SmallCategory CPcech] [SmallCategory CS]
    {JU : GrothendieckTopology CU} {JP : GrothendieckTopology CP}
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS}
    [JU.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JP.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify JU AddCommGrpCat.{u+1}] [JU.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify JP AddCommGrpCat.{u+1}] [JP.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify JB AddCommGrpCat.{u+1}] [JB.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify JPcech AddCommGrpCat.{u+1}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify JS AddCommGrpCat.{u+1}] [JS.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {RU : Sheaf JU CommRingCat.{u+1}} {RP : Sheaf JP CommRingCat.{u+1}}
    {RB : Sheaf JB CommRingCat.{u+1}} {RPcech : Sheaf JPcech CommRingCat.{u+1}}
    {RS : Sheaf JS CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf RU))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf RP))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf RB))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (εP : Sheaf.RingedToposMorphism RP RPcech)
    (εB : Sheaf.RingedToposMorphism RU RB)
    (ηi : Sheaf.RingedToposMorphism RP RU)
    (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf ((Sheaf.ringedInverseImage fp.geometric).obj RPcech)))] :
    let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
    let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
    let gβ := ringedToposMorphismOfRingMap fp.structureMap
    let Fβ := Sheaf.modulePullback Bring RB gβ
    letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
    let LP := (unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{u+1} fdP)
    let LPcech := ringedToposCotangentComplex.{u+1} fdP
    let adjP := (Sheaf.derivedPullbackDirectImageAdjunction.{u+1} RP RPcech εP).derivedAdj
    let Lα := cotangentCochainComplexOfSheafMap.{u+1} αB
    let Ω' := (sheafDifferentialPair αB).1
    let b := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique αB).choose
    let Dg := Sheaf.ringedToposTotalLeftPullback Bring RB gβ
    let Du := Sheaf.ringedToposTotalLeftPullback RU RB εB
    let S := DerivedCategory.singleFunctor (SheafOfModules.{u+1} (ringCatSheaf RB)) 0
    ∀ {G : SheafOfModules.{u+1} (ringCatSheaf RU)}
      (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj LP ≅
        (DerivedCategory.singleFunctor _ 0).obj G)
      (e : DerivedCategory.Q.obj ((Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj Lα) ≅
        S.obj ((Sheaf.modulePullback RU RB εB).obj G)),
      ringedSquareToExtendedCotangent fp fdP εP εB ηi cmp ≫ e.hom =
        Du.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G →
      let N := (modulePullback RU RB εB).obj G
      ∀ t₀ : Fβ.obj Ω' ⟶ N,
      Dg.map b ≫ ringedToposSinglePullbackComparison gβ 0 Ω' ≫ S.map t₀ =
        (ringedToposPullbackCochainComparison Bring RB gβ).app Lα ≫ e.hom →
      let adj := modulePullbackDirectImageAdjunction Bring RB gβ
      let Ω := (sheafDifferentialPair fdP.structureMap).1
      let a := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique fdP.structureMap).choose
      let Dp := ringedToposTotalLeftPullback RPcech RB fp
      ∃ ψ : (modulePullback RPcech RB fp).obj Ω ⟶ N,
      (ringedToposDerivedPullbackSquareIso εP εB ηi fp cmp).hom.app LP ≫
        Dp.map (adjP.counit.app LPcech ≫ a) ≫ ringedToposSinglePullbackComparison fp 0 Ω ≫
        S.map ψ = Du.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G ∧
      (∀ (U : CPcech) (W : CB)
        (q : (fp.geometric.L.obj ((presheafToSheaf JPcech (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W))
        (y : RPcech.obj.obj (op U)),
        (ψ.val.app (op W)).hom (modulePullbackPointValue fp _ q ((sheafDifferentialPair fdP.structureMap).2.d y)) =
          ((adj.homEquiv Ω' N t₀).val.app (op W)).hom
            ((sheafDifferentialPair αB).2.d (cotangentPulledBackRingSections fp.geometric (𝟙 Bring) q y))) := by
  intro Bring αB gβ Fβ LP LPcech adjP Lα Ω' b Dg Du S G smooth e he N t₀ ht adj Ω a Dp
  let pGeom : Sheaf.RingedToposMorphism RPcech Bring := ⟨fp.geometric, 𝟙 Bring⟩
  let pFact : Sheaf.RingedToposMorphism.Iso (pGeom.comp gβ) fp := ringedToposFactorizationIso fp
  let Aring := (Sheaf.ringedInverseImage fp.geometric).obj
    ((Sheaf.ringedInverseImage fdP.geometric).obj RS)
  obtain ⟨E, hE, hEx⟩ := chartDifferential_augmentation fdP.structureMap αB pGeom (𝟙 Aring)
    (by rw [Category.comp_id, Category.id_comp])
  have hsquare := chartProjection_square fp fdP εP εB ηi cmp smooth e E t₀ hE ht he
  let ψ := (modulePullbackTwoIso pFact).inv.app Ω ≫
    (modulePullbackCompIso pGeom gβ).hom.app Ω ≫ Fβ.map E ≫ t₀
  refine Exists.intro ψ ?_
  refine And.intro ?_ ?_
  · with_reducible_and_instances exact hsquare
  intro U W q y
  with_reducible_and_instances
    refine chartFactor_differential fp fdP.structureMap N E t₀ (V := U) (U := W) q y ?_
  with_reducible_and_instances exact hEx U W q y
end HodgeAtoms.Stack
