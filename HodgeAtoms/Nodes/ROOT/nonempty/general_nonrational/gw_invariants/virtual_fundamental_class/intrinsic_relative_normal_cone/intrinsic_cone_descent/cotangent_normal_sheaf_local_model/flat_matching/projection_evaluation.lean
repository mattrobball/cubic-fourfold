module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_ordinary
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
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the projected derivation on absolute differentials after pulling around the chart square. -/
theorem chartProjection_evaluation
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
    (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB)) :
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
    ∀ {G : SheafOfModules.{u+1} (ringCatSheaf RU)}
      (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj LP ≅
        (DerivedCategory.singleFunctor _ 0).obj G)
      {T : Sheaf JP CommRingCat.{u+1}} (φ : T ⟶ RP) (_hx : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)).IsLE 0)
      (m : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ) ⟶ LP)
      (μ : (modulePullback RP RU ηi).obj ((DerivedCategory.homologyFunctor _ 0).obj LP) ⟶ G)
      (baseMap : (ringedInverseImage εP.geometric).obj T ⟶ (ringedInverseImage fdP.geometric).obj RS)
      (hbase : (ringedInverseImage εP.geometric).map φ ≫ εP.structureMap = baseMap ≫ fdP.structureMap),
      (ringedToposTotalLeftPullback RP RPcech εP).map m ≫ adjP.counit.app LPcech =
        ringedToposCotangentMap φ fdP.structureMap εP baseMap hbase →
      isChartSmoothEnd ηi LP G μ smooth →
      let N := (modulePullback RU RB εB).obj G
      let flatB := SheafOfModules.toSheaf (ringCatSheaf Bring) ⋙ sheafCompose JB (forget AddCommGrpCat.{u+1})
      let flatC := SheafOfModules.toSheaf (ringCatSheaf RB) ⋙ sheafCompose JB (forget AddCommGrpCat.{u+1})
      ∀ (ψ : (modulePullback RPcech RB fp).obj Ω ⟶ N)
        (L : SheafOfModules.{u+1} (ringCatSheaf Bring))
        (t : (sheafDifferentialPair αB).1 ⟶ L) (u₀ : flatB.obj L ⟶ flatC.obj N),
      (ringedToposDerivedPullbackSquareIso εP εB ηi fp cmp).hom.app LP ≫
        Dp.map (adjP.counit.app LPcech ≫ a) ≫ ringedToposSinglePullbackComparison fp 0 Ω ≫
        S.map ψ = Du.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G →
      let w (Z : CB) (x : Bring.obj.obj (op Z)) :=
        u₀.hom.app (op Z) (t.val.app (op Z) ((sheafDifferentialPair αB).2.d x))
      (∀ (U : CPcech) (W : CB)
        (q : (fp.geometric.L.obj ((presheafToSheaf JPcech (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W))
        (y : RPcech.obj.obj (op U)),
        (ψ.val.app (op W)).hom (modulePullbackPointValue fp _ q ((sheafDifferentialPair fdP.structureMap).2.d y)) =
          w W (cotangentPulledBackRingSections fp.geometric (𝟙 _) q y)) →
      let M := (sheafDifferentialPair φ).1
      let H := DerivedCategory.homologyFunctor (SheafOfModules.{u+1} (ringCatSheaf RP)) 0
      let γ := H.map (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app M
      ∃ z : M ⟶ H.obj LP, γ ≫ z = H.map m ∧
      ∀ {V : CP} {U : CU} {W : CB} (x : RP.obj.obj (op V))
        (p : (ηi.geometric.L.obj ((presheafToSheaf JP (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
        (q : (εB.geometric.L.obj ((presheafToSheaf JU (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W)),
      w W (cotangentPulledBackRingSections εB.geometric
        (RingedToposMorphism.squareBaseRingMap ηi fp εP εB (ringedToposIsoSymm cmp)).1 q
        (cotangentPulledBackRingSections ηi.geometric (𝟙 _) p x)) =
      modulePullbackPointValue εB G q ((μ.val.app (op U)).hom (modulePullbackPointValue ηi _ p
        ((z.val.app (op V)).hom ((sheafDifferentialPair φ).2.d x)))) := by
  intro Bring αB LPcech LP adjP Ω a Dp Du S G smooth T φ hx m μ baseMap hbase hm hs N flatB flatC ψ L t u₀ he w hw M H γ
  obtain ⟨B, hB, hBx⟩ := chartDifferential_augmentation φ fdP.structureMap εP baseMap hbase
  rw [← hm, Category.assoc] at hB
  obtain ⟨z,hz,heq⟩ := chartProjection_ordinary εP εB ηi fp cmp
    (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ).choose)
    hx
    (cotangentDegreeZeroAugmentation_existsUnique φ).choose_spec.2.1 B m μ ψ
    (adjP.counit.app LPcech ≫ a) smooth hs hB he
  refine ⟨z,hz,?_⟩
  intro V U W x p q
  have h := chartDifferential_square εP εB ηi fp cmp fdP.structureMap B
    ((modulePullback RP RU ηi).map z ≫ μ) ψ heq x ((sheafDifferentialPair φ).2.d x)
    (fun Z r => hBx V Z r x) L t u₀ hw p q
  exact h.trans (congrArg (modulePullbackPointValue εB G q)
    (congrArg (μ.val.app (op U)).hom (modulePullbackPointValue_naturality ηi z p _)))
end HodgeAtoms.Stack
