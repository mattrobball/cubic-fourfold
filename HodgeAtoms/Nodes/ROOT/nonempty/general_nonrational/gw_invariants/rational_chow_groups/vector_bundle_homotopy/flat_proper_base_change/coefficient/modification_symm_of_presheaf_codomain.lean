module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A modification between strong transformations with discrete (presheaf)
codomain is symmetric: its components are morphisms in discrete categories,
hence invertible. Step of `genericChartCoarseOpenAtlasRestrict_exists`. -/
@[blueprint "modification_symm_of_presheaf_codomain"]
theorem strongTransModification_symm_ofPresheaf {A B : SchPseudofunctor.{u}}
    {P : SchemePresheaf.{u}} {f g : A.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} P)}
    (h : Pseudofunctor.StrongTrans.Modification f g) :
    Nonempty (Pseudofunctor.StrongTrans.Modification g f) :=
  modification_pointwise_iff.mpr
    (fun T x => (modification_pointwise_iff.mp ⟨h⟩ T x).symm)

end HodgeAtoms.Stack
