module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import Mathlib.CategoryTheory.Sites.Point.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- A total-site chart bearing a point element has a nonzero function ring. -/
@[blueprint "chart_lift_target_nontrivial"]
theorem chartLiftTargetNontrivial (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (k : ChartLift hS f hf a p) :
    Nontrivial ((chartLiftTargetDiagram hS f hf a p).obj k) := by
  apply (chartLiftTargetDiagram_obj_nontrivial_iff hS f hf a k).2
  have hpt : Nonempty (Points ((SimplicialSpaceEtaleSite.source).obj k.U).obj) := by
    by_contra hn
    have hcov : (⊥ : Sieve k.U) ∈ SimplicialSpaceEtaleSite.topology _ @IsEtaleSpaceHom k.U := by
      rw [SimplicialSpaceEtaleSite.topology_eq, ← Sieve.generate_bot]
      apply Precoverage.generate_mem_toGrothendieck
      apply (SimplicialSpaceEtaleSite.precoverage_mem_iff _ _ k.U _).2
      exact ⟨fun _ _ h => False.elim h, fun x => False.elim (hn ⟨x⟩)⟩
    obtain ⟨_, _, h, _⟩ := p.jointly_surjective _ hcov k.x
    exact h
  obtain ⟨x, _⟩ := Points.exists_rep hpt.some
  obtain ⟨K, hK, ⟨e⟩⟩ := x.isSpecOfField
  have : Nontrivial K := hK.nontrivial
  let γ : yoneda.obj x.S ⟶ k.U.obj.left.obj := yonedaEquiv.symm x.x
  let ρ := (AlgebraicGeometry.Scheme.ΓSpecIso K).hom.hom.comp
    ((representedGlobalSectionsEvaluation (AlgebraicGeometry.Spec K)).toRingHom.comp
      (globalFunctionsMap (yoneda.map e.inv ≫ γ)))
  exact ρ.domain_nontrivial

end HodgeAtoms.Stack
