module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- For DM stacks X, Y in the same universe and any g : X → Y, the DM derived pullback sends a
small-Hom derived object satisfying `IsDmSmallQcoh` on Y to one satisfying `IsDmSmallQcoh` on X. -/
@[blueprint "dm_derived_pullback_preserves_small_qcoh"]
theorem dmDerivedPullbackPreservesSmallQcoh {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (K : DerivedCategory (DifferentialStackModules Y)) (hK : IsDmSmallQcoh hY K) :
    IsDmSmallQcoh hX ((dmStackDerivedPullback g hY hX).obj K) := by
  rw [isDmSmallQcoh_iff] at hK ⊢
  rw [dmStackDerivedPullback_eq g hY hX]
  exact HodgeAtoms.Stack.stacksTag08F4DerivedPullbackQcoh g hY hX K hK

end HodgeAtoms
