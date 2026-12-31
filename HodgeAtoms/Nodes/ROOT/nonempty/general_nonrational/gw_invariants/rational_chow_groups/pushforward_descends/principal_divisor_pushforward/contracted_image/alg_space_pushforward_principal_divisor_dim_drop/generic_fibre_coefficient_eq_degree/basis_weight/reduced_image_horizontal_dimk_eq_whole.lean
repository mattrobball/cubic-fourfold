module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An integral closed substack of the target stack whose dimension is `k` equals any
whole integral closed substack of dimension `k`. Step of `reduced_image_horizontal`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_dimk_eq_whole"]
theorem genericFibre_basisWeight_reducedImage_horizontal_dimk_eq_whole {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (W₂ A : IntegralClosedSubstack (StackOver.ofAlgSpace M₂))
    (hW₂top : W₂.W.objects.prop = ⊤)
    (hW₂dim : W₂.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hAdim : A.dimension = WithBot.some (Int.toNat k : ℕ∞)) :
    A = W₂ := by
  apply closedSubstack_eq_of_le_of_dimension_le A W₂ _ _ _
  · exact ClosedSubstack.le_iff.mpr (fun T x _ => by rw [hW₂top]; trivial)
  · rw [hW₂dim]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  · rw [hW₂dim, hAdim]

end HodgeAtoms.Stack
