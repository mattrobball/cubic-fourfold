module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_evaluation.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Express a comparison on the ringed topoi for use in the adjunction. -/
noncomputable def coinductionRingedToposMap
    {X U : StackInGroupoids.{0}} (p a : StackInGroupoids.Hom U X)
    (hX : IsDeligneMumford X) (hG : IsDeligneMumford U)
    (K : DerivedCategory (DifferentialStackModules X))
    (k : (@dmStackDerivedPullback X U p hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory U)).obj K ⟶ (@dmStackDerivedPullback X U a hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory U)).obj K) :
    (ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism p hX hG)).obj K ⟶
      (ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism a hX hG)).obj K := by
  unfold dmStackDerivedPullback at k
  exact k

end HodgeAtoms
