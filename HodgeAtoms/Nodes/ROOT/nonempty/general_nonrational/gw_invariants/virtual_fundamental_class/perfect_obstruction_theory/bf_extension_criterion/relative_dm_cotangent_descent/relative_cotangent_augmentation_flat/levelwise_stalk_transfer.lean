module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.RingHom.Flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.filtered_colimit_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.smooth_colimit_presentation
import Mathlib.RingTheory.Smooth.Flat

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

/-- Smoothness of every level augmentation implies flatness on every stalk of
the total small étale site. -/
@[blueprint "HodgeAtoms.Stack.relativeCotangentAugmentation_stalkMap_flat_of_levelwiseSmooth"]
theorem relativeCotangentAugmentation_stalkMap_flat_of_levelwiseSmooth
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (hLevel : ∀ n : SemiSimplexCategoryᵒᵖ,
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (relativeCechSourceAugmentation hS f hf a n))
    (p : GrothendieckTopology.Point.{u + 1}
      (SimplicialSpaceEtaleSite.topology
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))) :
    RingHom.Flat (((p.sheafFiber (A := CommRingCat.{u + 1})).map
      (relativeCotangentAugmentation hS f hf a hX).structureMap).hom) := by
  obtain ⟨K, _, _, A, B, φ, hφ, ⟨e⟩⟩ :=
    relativeCotangentAugmentation_stalkMap_smoothColimit hS f hf a hX hLevel p
  have hcol : RingHom.Flat (Limits.colimMap φ).hom :=
    HodgeAtoms.ringHomFlat_colimMap_of_isFiltered φ (fun k => (hφ k).flat)
  have hw := Arrow.iso_w' e.symm
  rw [hw]
  simp only [CommRingCat.hom_comp]
  repeat (first
    | exact hcol
    | exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
    | apply RingHom.Flat.comp)

end HodgeAtoms.Stack
