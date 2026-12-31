module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.RingTheory.LocalRing.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.local_stalk_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_colimit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_filtered
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_affine_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.chart_lift_target_nontrivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.chart_lift_affine_target_unit_cover
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The two structure-sheaf stalks at a point of the total small étale site are local rings. -/
@[blueprint "relative_cotangent_augmentation_stalk_rings_local"]
theorem relativeCotangentAugmentation_stalkRings_local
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
      let ε := relativeCotangentAugmentation hS f hf a hX
      let A : Type (u + 1) := ↑((p.sheafFiber (A := CommRingCat.{u + 1})).obj
        ((Sheaf.ringedInverseImage ε.geometric).obj
          (structureSheafCommRing X.toSchPseudofunctor)))
      let B : Type (u + 1) := ↑((p.sheafFiber (A := CommRingCat.{u + 1})).obj
        (SimplicialSpaceEtaleSite.structureSheaf D))
      IsLocalRing A ∧ IsLocalRing B := by
  intro D J p ε A B
  have := chartLiftIsFiltered hS f hf a hX p
  obtain ⟨_, eB, _⟩ := chartLiftColimit hS f hf a hX p
  let T := chartLiftTargetDiagram hS f hf a p
  have : ∀ i, Nontrivial (T.obj i) := chartLiftTargetNontrivial hS f hf a p
  have : Nontrivial (colimit T : CommRingCat.{u + 1}) :=
    CommRingCat.FilteredColimits.nontrivial (colimit.isColimit T)
  have : Nontrivial B := eB.inv.hom.domain_nontrivial
  have : IsLocalRing B := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    obtain ⟨i, r, hr⟩ := Concrete.colimit_exists_rep T (eB.inv.hom x)
    obtain ⟨j, hj, ⟨g⟩⟩ := chartLiftAffineRefinement hS f hf a p i
    obtain ⟨l, t, hu⟩ := chartLiftAffineTargetUnitCover hS f hf a p j hj ((T.map g).hom r)
    let v := ((colimit.ι T l) ≫ eB.hom).hom
    have he : v ((T.map t).hom ((T.map g).hom r)) = x := by
      have hr' : (colimit.ι T i).hom r = eB.inv.hom x := hr
      dsimp only [v]
      rw [CommRingCat.comp_apply, ← CommRingCat.comp_apply (T.map t), colimit.w,
        ← CommRingCat.comp_apply (T.map g), colimit.w, hr',
        ← CommRingCat.comp_apply, eB.inv_hom_id, CommRingCat.id_apply]
    rcases hu with hu | hu
    · exact Or.inl (he ▸ hu.map v)
    · right
      rw [← he, ← map_one v, ← map_sub, ← map_one (T.map t).hom, ← map_sub]
      exact hu.map v
  let ψ : A →+* B := ((p.sheafFiber (A := CommRingCat.{u + 1})).map ε.structureMap).hom
  have : IsLocalHom ψ := relativeCotangentAugmentation_stalkMap_local hS f hf a hX p
  have : Nontrivial A := ψ.domain_nontrivial
  refine ⟨IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun x => ?_), inferInstance⟩
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (ψ x)).imp (isUnit_of_map_unit ψ x) ?_
  rw [← map_one ψ, ← map_sub]
  exact isUnit_of_map_unit ψ _

end HodgeAtoms.Stack
