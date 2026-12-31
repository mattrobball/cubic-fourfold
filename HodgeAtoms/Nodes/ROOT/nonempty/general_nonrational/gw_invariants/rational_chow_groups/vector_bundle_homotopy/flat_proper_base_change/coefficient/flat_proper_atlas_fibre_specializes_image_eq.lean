module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A specialization in the representing scheme `T` maps to an equality in
the atlas scheme `U`: its image points over the stack point of `W` are the
generic point (any two generic points of the integral substack agree), and
comparable points of a representable étale chart over the same stack point
are equal. Step of `flat_proper_atlas_fibre_zero_dim_of_generic`. -/
@[blueprint "flat_proper_atlas_fibre_specializes_image_eq"]
theorem flatProperAtlasFibreSpecializesImageEq {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (U T : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (h : T ⟶ U)
    (hgenT : ∀ t : T, closure {StackPoints.ofScheme aU (h t)} = Set.univ) :
    ∀ a b : T, a ⤳ b → h a = h b := by
  intro a b hab
  have hspU : h a ⤳ h b := hab.map h.continuous
  have heq : StackPoints.ofScheme aU (h a) = StackPoints.ofScheme aU (h b) :=
    integralSubstack_genericPoint_eq S W aU (h a) (hgenT a) aU (h b) (hgenT b)
  exact etaleChart_eq_of_specializes_of_map_eq (W.W.toStackOver S)
    (closedSubstack_inherits_stack_properties S W) aU haU (h a) (h b) hspU heq

end HodgeAtoms.Stack
