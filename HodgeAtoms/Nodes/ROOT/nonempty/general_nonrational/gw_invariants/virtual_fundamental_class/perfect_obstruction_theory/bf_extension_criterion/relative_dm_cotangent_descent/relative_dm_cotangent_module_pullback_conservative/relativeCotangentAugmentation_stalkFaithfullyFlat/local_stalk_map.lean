module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.CategoryTheory.Sites.Point.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_colimit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_filtered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_affine_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.filtered_colimit_local_of_unit_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.chart_lift_affine_source_unit_refinement
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The stalk map induced by the augmentation is a local homomorphism. -/
@[blueprint "relative_cotangent_augmentation_stalk_map_local"]
theorem relativeCotangentAugmentation_stalkMap_local
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let J := SimplicialSpaceEtaleSite.topology D
    ∀ (p : J.Point.{u + 1}),
      IsLocalHom (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (relativeCotangentAugmentation hS f hf a hX).structureMap).hom) := by
  intro D J p
  have := chartLiftIsFiltered hS f hf a hX p
  obtain ⟨eA, eB, h⟩ := chartLiftColimit hS f hf a hX p
  let A := chartLiftSourceDiagram hS f hf a p
  let B := chartLiftTargetDiagram hS f hf a p
  let φ : A ⟶ B := chartLiftMap hS f hf a p
  have : IsLocalHom (colimMap φ).hom := by
    apply isLocalHom_colimMap_of_unit_refinement
    intro i x hx
    obtain ⟨j, hj, ⟨g⟩⟩ := chartLiftAffineRefinement hS f hf a p i
    have hjx : IsUnit ((φ.app j).hom ((A.map g).hom x)) := by
      rw [← CommRingCat.comp_apply, φ.naturality, CommRingCat.comp_apply]
      exact hx.map (B.map g).hom
    obtain ⟨l, t, ht⟩ := chartLiftAffineSourceUnitRefinement hS f hf a p j hj _ hjx
    refine ⟨l, g ≫ t, ?_⟩
    rw [A.map_comp, CommRingCat.comp_apply]
    exact ht
  let ψ := (p.sheafFiber (A := CommRingCat.{u + 1})).map
    (relativeCotangentAugmentation hS f hf a hX).structureMap
  have h' : ψ ≫ eB.inv = eA.inv ≫ colimMap φ := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
      using congrArg (fun t => eA.inv ≫ t ≫ eB.inv) h
  apply IsLocalHom.mk
  intro x hx
  have hu : IsUnit ((colimMap φ).hom (eA.inv.hom x)) := by
    rw [← CommRingCat.comp_apply, ← h', CommRingCat.comp_apply]
    exact hx.map eB.inv.hom
  have hv := (isUnit_of_map_unit (colimMap φ).hom _ hu).map eA.hom.hom
  rw [← CommRingCat.comp_apply, eA.inv_hom_id] at hv
  exact hv

end HodgeAtoms.Stack
