module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.dmPresentationAugmentation_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.dmPresentationAugmentation_level_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_source_map_exists_coherent

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a compatible presentation of a morphism of Deligne–Mumford stacks, cotangent base
change along the square formed by the induced map of total Čech sites and the two
augmentations is an isomorphism: level by level it is flat base change along the smooth
target chart followed by étale localization. -/
@[blueprint "dm_presentation_augmentation_cotangent_base_change_iso"]
theorem dmPresentationAugmentationCotangentBaseChange_isIso
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (B : RelativeDmCotangentPresentation (X := X) (S := S) f)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    let idT : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idT' : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdT := stackIdentity_isRepresentable X
    let hIdT' := stackIdentity_isRepresentable S
    let g := inducedEtaleRingedToposMorphism f hS hX
    let cell : f ≫ idT' ≅ idT ≫ f :=
      Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f ≪≫
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS.isAlgebraicStack hX.isAlgebraicStack
      idT' idT hIdT' hIdT f f cell B.base B.source B.chartMap B.chartComm
    let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idT hIdT B.source hX
    let ε' := relativeCotangentAugmentation hS.isAlgebraicStack idT' hIdT' B.base hS
    let diagram := representedSmoothCech X hX.isAlgebraicStack B.source
    letI := cechSiteHasDerivedCategory diagram
    ∀ (qAux : _ ⟶ _)
        (points : relativeCechSquareHasPoints hS.isAlgebraicStack hX.isAlgebraicStack
          idT' idT hIdT' hIdT f f cell B.base B.source B.chartMap B.chartComm d qAux)
        (δ : Sheaf.RingedToposMorphism.Iso (ε'.comp φ) (g.comp ε))
        (δ' : Sheaf.RingedToposMorphism.Iso (g.comp ε) (ε'.comp φ)),
      δ'.toGeometricIso.alpha = δ.toGeometricIso.alpha.symm →
      relativeCechSquareAugmentationOnRepresentables hS hX
        hS.isAlgebraicStack hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell
        B.base B.source B.chartMap B.chartComm points δ →
      IsIso (ringedToposCotangentBaseChange.{u + 1} g φ ε' ε δ') := by
  intro idT idT' hIdT hIdT' g cell d φ ε ε' diagram qAux points δ δ' hα hrep
  refine dmPresentationAugmentation_of_levelwise hX hS f B ?_ qAux points δ δ' hα hrep
  intro n instU instV hUn hVn dmap augX augS dn rf rdn raugX raugS δn
  obtain ⟨hπ, -⟩ := relativeDmCotangentPresentation_cechLevel_etale hX hS.isAlgebraicStack B n
  obtain ⟨r, hrFst, hrSnd, hr, hcoh⟩ :=
    relativeDmCotangentPresentation_cechSourceMap_exists_coherent
      hX.isAlgebraicStack hS.isAlgebraicStack B n
  exact dmPresentationAugmentation_level_isIso_of_etale hX hS (d.app n)
    (relativeCechSourceAugmentation hX.isAlgebraicStack idT hIdT B.source n)
    (relativeCechSourceAugmentation hS.isAlgebraicStack idT' hIdT' B.base n)
    hπ r hr hrFst hrSnd
    (relativeCechSquareSourceAugmentationCell hS.isAlgebraicStack
      hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell B.base B.source
      B.chartMap B.chartComm n)
    hcoh δn

end HodgeAtoms.Stack
