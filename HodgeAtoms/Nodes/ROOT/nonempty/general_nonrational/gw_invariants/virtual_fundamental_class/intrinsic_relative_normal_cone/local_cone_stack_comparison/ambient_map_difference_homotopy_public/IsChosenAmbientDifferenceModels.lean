module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_conormal_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_models_public.AmbientDifferenceModels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.CategoryTheory.Preadditive.Comma

@[expose] public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))



set_option backward.isDefEq.respectTransparency false in
/-- Characterizes ambient difference models witnessed by finite locally free degree-zero
cotangent models for the fixed smooth atlas, smooth-chart compatible conormal differentials
and chart identifications, and the unique pulled-back degree-zero comparison maps along
both legs. -/
structure IsChosenAmbientDifferenceModels
    {B : Scheme.{0}} (S : StackOver B) (hS : IsAlgebraicStack S.X)
    (P P' U U' : Over B)
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q₀ q₁ : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Smooth q₀.left] [Smooth q₁.left]
    (overS₀ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₀.left).vcomp p) ≅ p')
    (overS₁ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₁.left).vcomp p) ≅ p')
    (sq₀ : i' ≫ q₀ = h ≫ i) (sq₁ : i' ≫ q₁ = h ≫ i)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (M : AmbientDifferenceModels p p' i.left i'.left h.left) : Prop where
  compatible :
    match M with
    | ⟨Ω, Ω', chartIso, chartIso', d, d', diff₀, diff₁⟩ =>
      let RP := ringCatSheaf (SmallRing P.left)
      let RP' := ringCatSheaf (SmallRing P'.left)
      haveI := derivedSheafLocallySmall.{1} RP
      haveI := derivedSheafLocallySmall.{1} RP'
      let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := DerivedInstance RP
      let locP' : HasDerivedCategory.{1} (SheafOfModules.{1} RP') := DerivedInstance RP'
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'.left)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P.left) (S := S.X) (f := p) hP hS a
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P'.left) (S := S.X) (f := p') hP' hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P.left) S.X
        p hP hS A locP
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P'.left) S.X
        p' hP' hS A' locP'
      Scheme.Modules.isFiniteLocallyFree P.left Ω ∧
      Scheme.Modules.isFiniteLocallyFree P'.left Ω' ∧
      ∃ (model : uliftModulePresheaf.{1} P.left.ringCatSheaf.obj Ω.val ≅
          schemeEtaleZariskiModulePresheaf P.left ((@DerivedCategory.homologyFunctor _ _ _ locP 0).obj L))
        (model' : uliftModulePresheaf.{1} P'.left.ringCatSheaf.obj Ω'.val ≅
          schemeEtaleZariskiModulePresheaf P'.left ((@DerivedCategory.homologyFunctor _ _ _ locP' 0).obj L')),
        @IsSmoothChartConormalCompatible S.X hS P.left U.left p hP a locP i.left _
          Ω model d chartIso ∧
        @IsSmoothChartConormalCompatible S.X hS P'.left U'.left p' hP' a locP' i'.left _
          Ω' model' d' chartIso' ∧
        let differentialMap := fun (q : P' ⟶ P) [Smooth q.left]
            (overS :
              (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
                (schemeStackMap q.left).vcomp p) ≅ p') (sq : i' ≫ q = h ≫ i) =>
          let qStack : SS P'.left ⟶ SS P.left := schemeStackMap q.left
          let cell := overS ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p').symm
          have comparison := @RelativeDmCotangentDescent (schemeStack P.left) S.X
            (schemeStack P'.left) S.X hP hP' hS hS p p'
            qStack (𝟙 S.X.toSchPseudofunctor) cell A A' locP locP'
          have degreeZero := @flatSchemeDegreeZeroComparison P.left P'.left q.left inferInstance
            locP locP' L L' Ω Ω' model model'
          have Ωmap := (degreeZero.choose_spec.choose_spec comparison.val).exists.choose
          pullbackAmbientDifferential i.left i'.left h.left q.left
            (congrArg Over.Hom.left sq) Ω Ω' Ωmap
        diff₀ = differentialMap q₀ overS₀ sq₀ ∧
        diff₁ = differentialMap q₁ overS₁ sq₁

set_option backward.isDefEq.respectTransparency false in
/-- Unpack a chosen-models witness: the degree-zero comparison map for the first
leg, together with the two smooth-chart conormal compatibilities for the
degree-zero models of the chosen models. -/
theorem IsChosenAmbientDifferenceModels.unpack
    {B : Scheme.{0}} (S : StackOver B) (hS : IsAlgebraicStack S.X)
    (P P' U U' : Over B)
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q₀ q₁ : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Smooth q₀.left] [Smooth q₁.left]
    (overS₀ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₀.left).vcomp p) ≅ p')
    (overS₁ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₁.left).vcomp p) ≅ p')
    (sq₀ : i' ≫ q₀ = h ≫ i) (sq₁ : i' ≫ q₁ = h ≫ i)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (M : AmbientDifferenceModels p p' i.left i'.left h.left)
    (hM : IsChosenAmbientDifferenceModels S hS P P' U U' p p' hp hp' i i' h q₀ q₁
      overS₀ overS₁ sq₀ sq₁ a M) :
    let RP := ringCatSheaf (SmallRing P.left)
    let RP' := ringCatSheaf (SmallRing P'.left)
    haveI := derivedSheafLocallySmall.{1} RP
    haveI := derivedSheafLocallySmall.{1} RP'
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := DerivedInstance RP
    let locP' : HasDerivedCategory.{1} (SheafOfModules.{1} RP') := DerivedInstance RP'
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'.left)
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P.left) (S := S.X) (f := p) hP hS a
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas
      (X := schemeStack P'.left) (S := S.X) (f := p') hP' hS a
    let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P.left) S.X
      p hP hS A locP
    let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P'.left) S.X
      p' hP' hS A' locP'
    ∃ (Ωmap : (Scheme.Modules.pullback q₀.left).obj M.Ω ⟶ M.Ω')
      (model : uliftModulePresheaf.{1} P.left.ringCatSheaf.obj M.Ω.val ≅
        schemeEtaleZariskiModulePresheaf P.left
          ((@DerivedCategory.homologyFunctor _ _ _ locP 0).obj L))
      (model' : uliftModulePresheaf.{1} P'.left.ringCatSheaf.obj M.Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P'.left
          ((@DerivedCategory.homologyFunctor _ _ _ locP' 0).obj L')),
      M.diff₀ = pullbackAmbientDifferential i.left i'.left h.left q₀.left
        (congrArg Over.Hom.left sq₀) M.Ω M.Ω' Ωmap ∧
      @IsSmoothChartConormalCompatible S.X hS P.left U.left p hP a locP i.left _
        M.Ω model M.d M.chartIso ∧
      @IsSmoothChartConormalCompatible S.X hS P'.left U'.left p' hP' a locP' i'.left _
        M.Ω' model' M.d' M.chartIso' := by
  obtain ⟨Ω, Ω', chartIso, chartIso', d, d', diff₀, diff₁⟩ := M
  obtain ⟨hΩflf, hΩ'flf, model, model', hc, hc', hdiff0, hdiff1⟩ := hM.compatible
  exact ⟨_, model, model', hdiff0, hc, hc'⟩

end HodgeAtoms.Stack
