module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.isChartConormalCochainModel.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedSquareToExtendedCotangent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentBaseRingMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_isos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.augmentation_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_double_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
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

set_option backward.isDefEq.respectTransparency false in
def HasRingedConormalEndpoints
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
    {M G : SheafOfModules.{w} (ringCatSheaf RU)} (d : M ⟶ G)
    (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj
        ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{w} fdP)) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (ringedToposCotangentComplex.{w} ηi) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) : Prop :=
  let EU := SheafOfModules.{w} (ringCatSheaf RU)
  let ModB := SheafOfModules.{w} (ringCatSheaf RB)
  let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
  let αB := (Sheaf.ringedInverseImage fp.geometric).map fdP.structureMap
  let βB := fp.structureMap
  let ModBring := SheafOfModules.{w} (ringCatSheaf Bring)
  letI := derivedSheafLocallySmall (ringCatSheaf Bring)
  letI : HasDerivedCategory.{w} ModBring :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso ModBring (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModBring))
  let toX := ringedSquareToExtendedCotangent.{w} fp fdP εP εB ηi cmp
  let gβ := ringedToposMorphismOfRingMap βB
  let Fβ := Sheaf.modulePullback Bring RB gβ
  letI : Fβ.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Bring RB gβ).choose
  let X := (Fβ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cotangentCochainComplexOfSheafMap.{w} αB)
  let pullB := Sheaf.modulePullback RU RB εB
  letI : pullB.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RB εB).choose
  let pullLeftB := Sheaf.ringedToposTotalLeftPullback RU RB εB
  let closedBC := ringedToposCotangentBaseChange.{w} ηi fp εP εB (ringedToposIsoSymm cmp)
  let dBmod : pullB.obj M ⟶ pullB.obj G := pullB.map d
  let tU := DerivedCategory.TStructure.t (C := EU)
  let tB := DerivedCategory.TStructure.t (C := ModB)
    ∃ (pSmooth : X ⟶ (CochainComplex.singleFunctor ModB 0).obj (pullB.obj G))
      (kM : cotangentKernelInQuotientRing.{w} βB ≅ pullB.obj M)
      (eβ : (tB.truncGE (-1)).obj (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} βB)) ≅
        ((DerivedCategory.singleFunctor ModB 0).obj (cotangentKernelInQuotientRing.{w} βB))⟦(1 : ℤ)⟧)
      (conormalMapB : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{w} (αB ≫ βB)) ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor ModB (-1)).obj (Arrow.mk dBmod))),
      toX ≫ DerivedCategory.Q.map pSmooth ≫
          (DerivedCategory.singleFunctorIsoCompQ ModB 0).inv.app (pullB.obj G) =
        pullLeftB.map smooth.hom ≫ ringedToposSinglePullbackComparison εB 0 G ∧
      isCotangentConormalTruncation.{w} βB eβ ∧
      closedBC ≫ (tB.truncGEπ (-1)).app _ ≫ eβ.hom ≫
          ((DerivedCategory.singleFunctor ModB 0).map kM.hom)⟦(1 : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctors ModB).shiftIso 1 (-1) 0 (by simp)).hom.app (pullB.obj M) =
        pullLeftB.map ((tU.truncGEπ (-1)).app _ ≫ closed.hom ≫
            ((DerivedCategory.singleFunctors EU).shiftIso 1 (-1) 0 (by simp)).hom.app M) ≫
          ringedToposSinglePullbackComparison εB (-1) M ∧
      isRingedConormalCochainComparison.{w} αB βB dBmod kM pSmooth conormalMapB

set_option backward.isDefEq.respectTransparency false in
theorem isRingedSquareConormalModel_of_endpoints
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
    [HasWeakSheafify JB AddCommGrpCat.{w}] [JB.WEqualsLocallyBijective AddCommGrpCat.{w}]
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
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
    IsIso fq.structureMap →
    IsIso ((Sheaf.derivedPullbackDirectImageAdjunction.{w} RP RPcech εP).derivedAdj.counit.app
      (ringedToposCotangentComplex.{w} fdP)) →
    IsIso (ringedToposCotangentBaseChange.{w} ηi fp εP εB (ringedToposIsoSymm cmp)) →
    PreservesFiniteLimits (Sheaf.modulePullback RU RB εB) →
    IsIso ((Sheaf.derivedPullbackDirectImageAdjunction.{w} RU RB εB).derivedAdj.unit.app
      (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))) →
    HasRingedConormalEndpoints fp fdP εP εB ηi cmp d smooth closed →
    ∃ cB, isRingedSquareConormalModel fp fq fdP fdB εP εB ηi δ cmp d smooth closed cB := by
  let Bring := (Sheaf.ringedInverseImage fp.geometric).obj RPcech
  let ModBring := SheafOfModules.{w} (ringCatSheaf Bring)
  letI := derivedSheafLocallySmall (ringCatSheaf Bring)
  letI : HasDerivedCategory.{w} ModBring :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso ModBring (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModBring))
  intro hq hε hbc hlim hu endpoints
  obtain ⟨pSmooth, kM, eβ, conormalMapB, hs, hβ, hc, hco⟩ := endpoints
  have ha := isIso_squareBaseRingMap_of_structureMap fdP fdB fq fp δ
  refine isRingedSquareConormalModel_of_cech fp fq fdP fdB εP εB ηi δ cmp d smooth closed
    ha ?_ ?_ hbc ?_ hu pSmooth kM eβ conormalMapB hs hβ hc hco
  · exact isIso_ringedCotangentBaseRingMap _ _ _ _
  · exact isIso_ringedSquareToExtendedCotangent fp fdP εP εB ηi cmp hε
  · exact ringedDoublePullback_isIso_of_exact εB d

set_option backward.isDefEq.respectTransparency false in
theorem isIso_structureMap_identityAtlas {S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S)
    (hId : IsRepresentableWith (fun _ _ _ => True) (𝟙 S.toSchPseudofunctor))
    (a a' : SmoothAtlas S.toSchPseudofunctor) (ha : a' = a)
    (b : a'.U ⟶ a.U) (hb : b = eqToHom (congrArg SmoothAtlas.U ha))
    (e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ 𝟙 S.toSchPseudofunctor) :
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 a.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id a.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj a.U)
    let ep := Bicategory.whiskerRightIso u₀ a.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack a.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) a.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack a.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) a.map).symm
    let idS := 𝟙 S.toSchPseudofunctor
    let c := (ρ_ idS) ≪≫ (λ_ idS).symm
    let Q := relativeCechSquareSourceMap hS hS idS idS hId hId idS idS c a a' b e
    HEq e ep → IsIso (SimplicialSpaceEtaleSite.ringedToposMorphism Q
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism Q)).structureMap := by
  subst a'
  intro u₀ ep idS c Q he
  have hq := eq_of_heq (relativeCechSquareSourceMap_identityAtlas hS hId a a rfl b hb e he).1
  suffices ∀ t : (SimplicialSpaceEtaleSite.pullbackFunctor Q).IsContinuous
        (SimplicialSpaceEtaleSite.topology _) (SimplicialSpaceEtaleSite.topology _) ∧
        RepresentablyFlat (SimplicialSpaceEtaleSite.pullbackFunctor Q),
      IsIso (SimplicialSpaceEtaleSite.ringedToposMorphism Q t).structureMap from this (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism Q)
  change Q = 𝟙 _ at hq
  rw [hq]
  exact SimplicialSpaceEtaleSite.isIso_identityDiagram_structureMap _

end HodgeAtoms.Stack
