module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.descend_squares.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.post_composite
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public noncomputable section
open CategoryTheory.Pretriangulated
open DerivedCategory (Q)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

attribute [local instance] _root_.Child1


set_option backward.isDefEq.respectTransparency false in
/-- A normalized comparison on the square gives the transitivity comparison
for maps whose restrictions are the two cotangent maps of this square. -/
theorem isConormalTransitivityComparison_of_ringedSquare
    {CU CP CB CPcech CS CS' : Type w}
    [SmallCategory CU] [SmallCategory CP] [SmallCategory CB]
    [SmallCategory CPcech] [SmallCategory CS] [SmallCategory CS']
    {JU : GrothendieckTopology CU} {JP : GrothendieckTopology CP}
    {JB : GrothendieckTopology CB} {JPcech : GrothendieckTopology CPcech}
    {JS : GrothendieckTopology CS} {JS' : GrothendieckTopology CS'}
    [JU.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JP.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JB.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JPcech.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [JS'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify JU AddCommGrpCat.{w}] [JU.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JP AddCommGrpCat.{w}] [JP.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify JB AddCommGrpCat.{w}] [JB.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JPcech AddCommGrpCat.{w}] [JPcech.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS AddCommGrpCat.{w}] [JS.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify JS' AddCommGrpCat.{w}] [JS'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {RU : Sheaf JU CommRingCat.{w}} {RP : Sheaf JP CommRingCat.{w}}
    {RB : Sheaf JB CommRingCat.{w}} {RPcech : Sheaf JPcech CommRingCat.{w}}
    {RS : Sheaf JS CommRingCat.{w}} {RS' : Sheaf JS' CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RU))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RP))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RB))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf RPcech))]
    (fp : Sheaf.RingedToposMorphism RPcech RB)
    (fq : Sheaf.RingedToposMorphism RS RS')
    (fdP : Sheaf.RingedToposMorphism RS RPcech)
    (fdB : Sheaf.RingedToposMorphism RS' RB)
    (εP : Sheaf.RingedToposMorphism RP RPcech)
    (εB : Sheaf.RingedToposMorphism RU RB)
    (ηi : Sheaf.RingedToposMorphism RP RU)
    (δ : Sheaf.RingedToposMorphism.Iso (fdP.comp fp) (fq.comp fdB))
    (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    {M G : SheafOfModules.{w} (ringCatSheaf RU)} (d : M ⟶ G)
    (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj
        ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{w} fdP)) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (ringedToposCotangentComplex.{w} ηi) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (cB : (unboundedTotalDirectImage εB).obj (ringedToposCotangentComplex.{w} fdB) ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))
    {U I : DerivedCategory (SheafOfModules.{w} (ringCatSheaf RU))}
    (r : U ⟶ (unboundedTotalDirectImage εB).obj (ringedToposCotangentComplex fdB))
    (a : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj
      ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex fdP)) ⟶ U)
    (b : U ⟶ I)
    (closedI : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
  let EU := SheafOfModules.{w} (ringCatSheaf RU)
  let ModB := SheafOfModules.{w} (ringCatSheaf RB)
  let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
  let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
  let βB := fp.structureMap
  let baseMap := Sheaf.RingedToposMorphism.squareBaseRingMap.{w} fdP fdB fq fp δ
  let pullLeftB := Sheaf.ringedToposTotalLeftPullback RU RB εB
  let adjB := (Sheaf.derivedPullbackDirectImageAdjunction.{w} RU RB εB).derivedAdj
  let LBcech := ringedToposCotangentComplex.{w} fdB
  let closedBC := ringedToposCotangentBaseChange.{w} ηi fp εP εB (ringedToposIsoSymm cmp)
  let tU := DerivedCategory.TStructure.t (C := EU)
  let tB := DerivedCategory.TStructure.t (C := ModB)
  let LPcech := ringedToposCotangentComplex fdP
  let LP := (unboundedTotalDirectImage εP).obj LPcech
  let adjP := (Sheaf.derivedPullbackDirectImageAdjunction RP RPcech εP).derivedAdj
  let A := (ringedToposDerivedPullbackSquareIso εP εB ηi fp cmp).hom.app LP ≫
    (Sheaf.ringedToposTotalLeftPullback RPcech RB fp).map (adjP.counit.app LPcech) ≫
      ringedToposCotangentBaseChange fdP fdB fq fp δ
  let sh := ((DerivedCategory.singleFunctors EU).shiftIso 1 (-1) 0 (by simp)).hom.app M
  let n := (tU.truncGEπ (-1)).app I ≫ closedI.hom
  let ω := (tU.truncGEπ (-1)).app _ ≫ closed.hom ≫ sh
  ∀ (z : _ ⟶ Bring) (hz : z ≫ βB = fdB.structureMap)
    (bBase : (unboundedTotalDirectImage εB).obj LBcech ⟶ ringedToposCotangentComplex ηi),
    baseMap.1 ≫ z = αB →
    isRingedSquareConormalModel fp fq fdP fdB εP εB ηi δ cmp d smooth closed cB →
    IsIso (adjB.unit.app ((DerivedCategory.singleFunctor EU (-1)).obj M)) →
    IsIso (ringedToposSinglePullbackComparison εB (-1) M) →
    a ≫ r = adjB.homEquiv _ _ A →
    b ≫ n ≫ sh = r ≫ bBase ≫ ω →
    pullLeftB.map bBase ≫ closedBC = adjB.counit.app LBcech ≫
      cotangentIdentityChange fdB.structureMap βB z hz →
    Triangle.mk a b (n ≫ ((DerivedCategory.singleFunctor EU 0).map d)⟦(1 : ℤ)⟧' ≫
      smooth.inv⟦(1 : ℤ)⟧') ∈ distTriang (DerivedCategory EU) →
    isConormalTransitivityComparison d (Iso.refl _) a b smooth closedI (r ≫ cB) := by
  intro EU ModB Bring αB βB baseMap pullLeftB adjB LBcech closedBC tU tB LPcech LP adjP A sh n ω
  intro z hz bBase he hc hm hs ha hb hb₀ hd
  let ModBring := SheafOfModules.{w} (ringCatSheaf Bring)
  let := derivedSheafLocallySmall (ringCatSheaf Bring)
  let : HasDerivedCategory.{w} ModBring :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso ModBring (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModBring))
  let pullB := Sheaf.modulePullback RU RB εB
  let : pullB.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RB εB).choose
  unfold isRingedSquareConormalModel at hc
  obtain ⟨_, hPhi, _, _, ht, hu, pSmooth, kM, eβ, cRing, cPhi, hp, heβ, hclosed,
    hRing, hcmp, hcounit⟩ := hc
  rw [← hcmp] at hRing
  let w := cotangentIdentityChange fdB.structureMap βB z hz
  let v := w ≫ (tB.truncGEπ (-1)).app _ ≫ eβ.hom ≫
    ((DerivedCategory.singleFunctors ModB).shiftIso 1 (-1) 0 (by simp)).hom.app
      (cotangentKernelInQuotientRing βB) ≫ (DerivedCategory.singleFunctor ModB (-1)).map kM.hom
  refine isConormalTransitivityComparison_of_descent pullB pullLeftB (unboundedTotalDirectImage εB)
    adjB (Sheaf.ringedToposPullbackCochainComparison RU RB εB) d r a b smooth closedI
    cB cPhi A (bBase ≫ ω) v hu ht hm hs hcounit ha hb ?_ ?_ hd
  · change pullLeftB.map (bBase ≫ ω) ≫ ringedToposSinglePullbackComparison εB (-1) M = _
    rw [pullLeftB.map_comp, Category.assoc, ← hclosed, ← Category.assoc, hb₀]
    have hnat := ((DerivedCategory.singleFunctors ModB).shiftIso 1 (-1) 0 (by simp)).hom.naturality kM.hom
    simp only [v, w, Category.assoc]
    iterate 4 apply congrArg (_ ≫ ·)
    exact hnat
  · intro i' p' hi hp'
    obtain ⟨h₁, h₂⟩ := chartFactor_composite fp fdP.structureMap fdB.structureMap baseMap.1
      baseMap.2 z hz he (pullB.map d) kM pSmooth cPhi eβ i' p' hRing heβ hi hp'
    refine ⟨?_, h₂⟩
    change A ≫ cPhi = pullLeftB.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G ≫ Q.map i'
    unfold A
    rw [← Category.assoc (pullLeftB.map smooth.hom), ← hp, Category.assoc, Category.assoc,
      ringedToposCotangentBaseChange_def, h₁]
    have hid : Q.map pSmooth ≫
        (DerivedCategory.singleFunctorIsoCompQ ModB 0).inv.app (pullB.obj G) = Q.map pSmooth :=
      Category.comp_id (Q.map pSmooth)
    rw [hid]
    unfold ringedSquareToExtendedCotangent
    dsimp only
    simp only [Category.assoc]
    rfl

end HodgeAtoms.Stack
