module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The point space of the selected coarse space over a field has finite Krull dimension:
it has the dimension of the selected dense affine open, an affine scheme locally of finite
type over the field. Step of `coarseComplementImageGeneric`. -/
@[blueprint "selected_coarse_points_dim_lt_top"]
theorem selectedCoarsePointsDimLtTop {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) :
    topologicalKrullDim (Points (selectedCoarseDenseAffineOpen S W).1.left.obj) < ⊤ := by
  rw [← selectedCoarseDenseAffineOpen_dimension_eq_points S W]
  haveI : IsAffine (selectedCoarseDenseAffineOpen S W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties S W).1
  haveI : LocallyOfFiniteType
      (yoneda.preimage ((selectedCoarseDenseAffineOpen S W).2.2.2.1 ≫
        (selectedCoarseDenseAffineOpen S W).1.hom.hom)) :=
    coarseDenseAffine_locallyOfFiniteType S W
  exact lt_top_iff_ne_top.mpr
    (Stacks.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType K
      (yoneda.preimage ((selectedCoarseDenseAffineOpen S W).2.2.2.1 ≫
        (selectedCoarseDenseAffineOpen S W).1.hom.hom)))

end HodgeAtoms.Stack
