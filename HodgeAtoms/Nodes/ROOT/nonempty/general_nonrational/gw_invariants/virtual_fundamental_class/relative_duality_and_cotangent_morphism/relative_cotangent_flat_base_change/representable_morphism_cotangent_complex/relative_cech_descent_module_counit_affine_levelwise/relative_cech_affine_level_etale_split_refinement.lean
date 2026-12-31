module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_source_augmentation_representable_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_split_section_pair_to_etale_lift

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)

/-- Étale refinement of an affine level-`n` chart: a jointly surjective étale covering family
whose members admit a relative Čech étale lift to X with a section of the underlying
algebraic-space map. -/
@[blueprint "relative_cech_affine_level_etale_split_refinement"]
theorem relativeCechAffineLevelEtaleSplitRefinement
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject
      (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor)
    (_hV : IsAffineEtaleObject V) :
    ∃ (ι : Type u)
      (W : ι → AlgebraicSpaceEtaleObject
        (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor)
      (b : ∀ i, W i ⟶ V),
      Presieve.ofArrows W b ∈
          (etalePrecoverage
            (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor).coverings V ∧
        ∀ i, ∃ (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
          (p : relativeCechEtaleLift hS f hf a
            ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj (W i)) U0)
          (σ : U0.V ⟶
            ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj
              (W i)).obj.left),
          σ ≫ p.liftedMap = 𝟙 U0.V := by
  let D := CechDiagram X hS f hf a
  let Ln := ofAlgSpace (D.obj n)
  let g : StackInGroupoids.Hom Ln X := relativeCechSourceAugmentation hS f hf a n
  have hLn : IsDeligneMumford Ln := algebraicSpace_isDeligneMumford (D.obj n)
  have hg : IsRepresentableWith (HoldsViaSome @Smooth) g :=
    relativeCechSourceAugmentation_representable_smooth hS f hf a n
  obtain ⟨A, pA, hpA, ι, W, b, hb, hSplit⟩ :=
    sectionPairSmoothForwardEtaleLocalSplit g hX hLn hg V
  refine ⟨ι, W, b, hb, fun i ↦ ?_⟩
  obtain ⟨s, σ0, hσ0⟩ := hSplit i
  let U0 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj A, pA, hpA⟩
  let σ : U0.V ⟶
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj (W i)).obj.left := σ0
  obtain ⟨p, _, hpσ⟩ :=
    relativeCechSplitSectionPairToEtaleLift hS f hf a hX n (W i) U0 s σ hσ0
  exact ⟨U0, p, σ, hpσ⟩

end HodgeAtoms.Stack
