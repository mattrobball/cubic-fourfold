module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Map
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_sieve_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative.relativeCechTotalSite_verticalWitness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

/-- Every point of the total small étale site of the strictified relative Čech
diagram forms a conservative family. Geometric points of the level algebraic
spaces are enough, and the family of all points contains them. -/
theorem relativeCotangentAugmentation_points_conservative
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let J := SimplicialSpaceEtaleSite.topology D
    ObjectProperty.IsConservativeFamilyOfPoints
      (fun _ : GrothendieckTopology.Point.{u + 1} J => True) := by
  refine ObjectProperty.IsConservativeFamilyOfPoints.mk' ?_
  intro U R hR
  apply relativeCechTotalSite_sieve_covering hS f hf a U R
  intro x
  exact relativeCechTotalSite_verticalWitness _ U R hR x

end HodgeAtoms.Stack
