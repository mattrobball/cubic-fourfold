module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.totalCechRingedSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.simplicial_cotangent_homology_etale_over_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.relative_dm_cotangent_flat_level_etale

/-!
# Cotangent base change on the total Čech sites of a 2-cartesian square of stacks
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- For a map of relative Deligne-Mumford cotangent presentations over a 2-cartesian square of
algebraic stacks, with no flatness hypothesis, the cotangent base-change map on the total Čech étale
sites is an epimorphism on homology in degrees at least `-1` and a monomorphism on homology in
degrees at least `0`. -/
@[blueprint "relative_dm_cotangent_total_homology_epi_mono"]
theorem relativeDmCotangentTotalBaseChange_homology_epi_mono
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (hcart : HodgeAtoms.IsTwoCartesianWithCell f h g f' e)
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsAlgebraicStack X) (hX' : IsAlgebraicStack X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') :
    let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
        (att : SmoothAtlas Z.toSchPseudofunctor) :
        SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
      let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
      let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) att
      strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idZ att.map)
        (fun n => (models n).1.1) (fun n => (models n).1.2)
    let R₁ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (diagram X hX A.source))
    let M₁ := SheafOfModules.{u + 1} R₁
    letI := derivedSheafLocallySmall R₁
    letI : HasDerivedCategory.{u + 1} M₁ :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
    let R₂ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (diagram X' hX' A'.source))
    let M₂ := SheafOfModules.{u + 1} R₂
    letI := derivedSheafLocallySmall R₂
    letI : HasDerivedCategory.{u + 1} M₂ :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let p := relativeCechSquareSourceMap hX hX'
      idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX' idS' idX'
      hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    let δ := (P.totalCechRingedSquare hX hX' hS hS').choose_spec.choose
    let κ := ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ
    (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map κ)) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map κ)) := by
  intro diagram R₁ M₁ R₂ M₂ idX idX' idS idS' hIdX hIdX' hIdS hIdS' cellX cellS cellF cellF'
    p q d d' δ κ
  letI := derivedSheafLocallySmall R₁
  letI : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  letI := derivedSheafLocallySmall R₂
  letI : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  exact simplicialCotangentBaseChange_homology_epi_mono_of_etale_over_pullback d d' p q
    (P.totalCechRingedSquare hX hX' hS hS').choose δ
    (P.totalCechRingedSquare hX hX' hS hS').choose_spec.choose_spec
    (fun n hwn => relativeDmCotangentFlat_level_etale hX hX' hS hS' hcart P n hwn)

end HodgeAtoms.Stack
