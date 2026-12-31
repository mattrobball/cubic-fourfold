module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate.api

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- For any compatible augmentation cell, the presentation comparison is adjoint
to cotangent base change. -/
theorem chartClosedCounit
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
      let d := presentationCechMap hX hS.isAlgebraicStack B
      let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
      let ε := relativeCotangentAugmentation hX.isAlgebraicStack idT hIdT B.source hX
      let ε' := relativeCotangentAugmentation hS.isAlgebraicStack idT' hIdT' B.base hS
      let diagram := representedSmoothCech X hX.isAlgebraicStack B.source
      letI := cechSiteHasDerivedCategory diagram
      ∀ (qAux : _ ⟶ _)
          (points : relativeCechSquareHasPoints hS.isAlgebraicStack hX.isAlgebraicStack
            idT' idT hIdT' hIdT f f cell B.base B.source B.chartMap B.chartComm d qAux)
          (δ : Sheaf.RingedToposMorphism.Iso (ε'.comp φ) (g.comp ε)),
        relativeCechSquareAugmentationOnRepresentables hS hX
          hS.isAlgebraicStack hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell
          B.base B.source B.chartMap B.chartComm points δ →
        (dmCotangentPresentationIso hX hS f B).hom =
          ringedToposCotangentAugmentationMate.{u+1} g φ ε' ε (ringedToposIsoSymm δ) := by
  intro idT idT' hIdT hIdT' g cell d φ ε ε' diagram qAux points δ hδ
  let := cechSiteHasDerivedCategory diagram
  obtain ⟨q, v, σ, τ, hα, hv, hm⟩ :=
    (dmCotangentPresentationComparison_exists hX hS f B).choose_spec
  have hq : q = qAux := (relativeCechSquareHasPoints_unique
    hS.isAlgebraicStack hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell
    B.base B.source B.chartMap B.chartComm v points).2
  subst q
  have hs : σ = δ := relativeCechSquareAugmentationOnRepresentables_unique hS hX
    hS.isAlgebraicStack hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell
    B.base B.source B.chartMap B.chartComm points hv hδ
  subst σ
  have ht : τ = ringedToposIsoSymm δ :=
    Sheaf.RingedToposMorphism.Iso.eq_of_alpha_eq _ _ (hα.trans (ringedToposIsoSymm_alpha δ).symm)
  subst τ
  exact hm

end HodgeAtoms.Stack
