module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.TruncGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.ringedCotangentCompositionChainMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

section SingleSite

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]





end SingleSite

section ChartModel

attribute [local instance] _root_.Child1




set_option backward.isDefEq.respectTransparency false in
/-- On a relative cone embedding chart `U ↪ P → S`, a derived morphism from the
relative cotangent object of `U → S` to the two-term conormal complex `[M → G]` is
normalized by the cochain-level conormal comparison when, on a compatible Čech
presentation of `U → S` over the same base atlas as `P → S`, its descent agrees
with `isRingedSquareConormalModel` for the supplied `smooth` and `closed` ends. -/
def isChartConormalCochainModel
    {X S : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (chart : RelativeConeEmbeddingChart p)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))]
    {M G : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))}
    (d : M ⟶ G)
    (smooth : (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj (P.cotangentObject hP hS) ≅
      (DerivedCategory.singleFunctor _ 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (conormalMap : U.cotangentObject hU hS ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d))) : Prop := by
  let EU := SheafOfModules.{u + 1}
    (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
  let sU := (schemeStack chart.U).toSchPseudofunctor
  let sP := (schemeStack chart.P).toSchPseudofunctor
  let sS := S.toSchPseudofunctor
  let idU : sU ⟶ sU := 𝟙 _
  let idP : sP ⟶ sP := 𝟙 _
  let idS : sS ⟶ sS := 𝟙 _
  let hIdU := stackIdentity_isRepresentable (schemeStack chart.U)
  let hIdP := stackIdentity_isRepresentable (schemeStack chart.P)
  let hIdS := stackIdentity_isRepresentable S
  let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
      (a : SmoothAtlas Z.toSchPseudofunctor) : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u} :=
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) a
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idZ a.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let sqCell : schemeStackMap chart.i ≫ chart.toTarget ≅
      chart.toSource.vcomp p ≫ idS :=
    chart.overTarget ≪≫ (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm
  exact ∃ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
      (hBase : B.base = P.base)
      (Pmap : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i) idS sqCell),
    Pmap.baseMap = eqToHom (congrArg SmoothAtlas.U hBase) ∧
    let cellI := (Bicategory.rightUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).trans
      (Bicategory.leftUnitor (a := sU) (b := sP) (schemeStackMap chart.i)).symm
    let cellS := (Bicategory.rightUnitor (a := sS) (b := sS) idS).trans
      (Bicategory.leftUnitor (a := sS) (b := sS) idS).symm
    let cellP := (Bicategory.rightUnitor (a := sP) (b := sS) chart.toTarget).trans
      (Bicategory.leftUnitor (a := sP) (b := sS) chart.toTarget).symm
    let cellB := (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).trans
      (Bicategory.leftUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm
    let pCech := relativeCechSquareSourceMap hP.isAlgebraicStack hU.isAlgebraicStack
      idP idU hIdP hIdU (schemeStackMap chart.i) (schemeStackMap chart.i) cellI
      P.source B.source Pmap.sourceMap Pmap.sourceComm
    let qCech := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
      idS idS cellS P.base B.base Pmap.baseMap Pmap.baseComm
    let dP := relativeCechSquareSourceMap hS hP.isAlgebraicStack idS idP hIdS hIdP
      chart.toTarget chart.toTarget cellP P.base P.source P.chartMap P.chartComm
    let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack idS idU hIdS hIdU
      (chart.toSource.vcomp p) (chart.toSource.vcomp p) cellB B.base B.source B.chartMap B.chartComm
    let RP := SimplicialSpaceEtaleSite.structureSheaf (diagram (schemeStack chart.P) hP.isAlgebraicStack P.source)
    let RB := SimplicialSpaceEtaleSite.structureSheaf (diagram (schemeStack chart.U) hU.isAlgebraicStack B.source)
    let fp := SimplicialSpaceEtaleSite.ringedToposMorphism pCech
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pCech)
    let fq := SimplicialSpaceEtaleSite.ringedToposMorphism qCech
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qCech)
    let fdP := SimplicialSpaceEtaleSite.ringedToposMorphism dP
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dP)
    let fdB := SimplicialSpaceEtaleSite.ringedToposMorphism dB
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dB)
    let εP := relativeCotangentAugmentation hP.isAlgebraicStack idP hIdP P.source hP
    let εB := relativeCotangentAugmentation hU.isAlgebraicStack idU hIdU B.source hU
    let ηi := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    let Hsq := Pmap.totalSquares hP hU hS hS
    let δ : Sheaf.RingedToposMorphism.Iso (fdP.comp fp) (fq.comp fdB) := Hsq.1.choose_spec.choose
    let cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB) :=
      Hsq.2.choose_spec.choose_spec.choose
    let ModP := SheafOfModules.{u + 1} (ringCatSheaf RP)
    let ModB := SheafOfModules.{u + 1} (ringCatSheaf RB)
    letI := derivedSheafLocallySmall (ringCatSheaf RP)
    letI := derivedSheafLocallySmall (ringCatSheaf RB)
    letI : HasDerivedCategory.{u + 1} ModP :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso ModP (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModP))
    letI : HasDerivedCategory.{u + 1} ModB :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso ModB (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard ModB))
    let rUB : U.cotangentObject hU hS ⟶ B.cotangentObject hU hS :=
      (dmDerivedPullbackIdentityIso (schemeStack chart.U) hU).inv.app (U.cotangentObject hU hS) ≫
        (RelativeDmCotangentDescent hU hU hS hS
          (chart.toSource.vcomp p) (chart.toSource.vcomp p) idU idS
          ((Bicategory.leftUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).trans
            (Bicategory.rightUnitor (a := sU) (b := sS) (chart.toSource.vcomp p)).symm)
          U B).val
    let closedEtale :=
      (DerivedCategory.TStructure.t.truncGE (-1)).mapIso (schemeCotangentPresentationIso chart.i I) ≪≫
        closed
    HEq qCech (𝟙 (diagram S hS P.base)) ∧ IsIso qCech ∧ IsIso rUB ∧
    ∃ cB : B.cotangentObject hU hS ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk d)),
      isRingedSquareConormalModel.{u + 1} fp fq fdP fdB εP εB ηi δ cmp d smooth closedEtale cB ∧
      rUB ≫ cB = conormalMap

end ChartModel

end HodgeAtoms.Stack
