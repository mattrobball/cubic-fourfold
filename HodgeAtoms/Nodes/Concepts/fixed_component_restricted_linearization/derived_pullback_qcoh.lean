module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- The derived pull-back of a small quasi-coherent object along a morphism of
Deligne–Mumford stacks is small quasi-coherent. -/
theorem dmStackDerivedPullback_isDmSmallQcoh {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (K : DerivedCategory (DifferentialStackModules X)) (hK : IsDmSmallQcoh hX K) :
    IsDmSmallQcoh hY ((dmStackDerivedPullback g hX hY).obj K) := by
  rw [isDmSmallQcoh_iff hY]
  rw [dmStackDerivedPullback_eq g hX hY]
  exact HodgeAtoms.Stack.stacksTag08F4DerivedPullbackQcoh g hX hY K
    ((isDmSmallQcoh_iff hX K).mp hK)

end HodgeAtoms

end
