module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The scheme point construction `schemePoint B : B → Points (yoneda.obj B)` is
injective. Step of `genericChartCoarseOpenAtlasRestrict_exists`. -/
@[blueprint "scheme_point_injective"]
theorem schemePoint_injective (B : Scheme.{u}) :
    Function.Injective (schemePoint B) := by
  intro x y h
  rw [schemePoint_eq, schemePoint_eq] at h
  obtain ⟨L, hL, i, j, heq⟩ := points_mk_eq_iff.mp h
  obtain ⟨s⟩ := (isSpecOfField_subsingleton hL).2
  have hcomp : i ≫ B.fromSpecResidueField x = j ≫ B.fromSpecResidueField y := by
    simpa using heq
  have hs : (i ≫ B.fromSpecResidueField x) s = (j ≫ B.fromSpecResidueField y) s := by
    rw [hcomp]
  have hx : (B.fromSpecResidueField x) (i s) = x :=
    Scheme.fromSpecResidueField_apply x (i s)
  have hy : (B.fromSpecResidueField y) (j s) = y :=
    Scheme.fromSpecResidueField_apply y (j s)
  have happly : (B.fromSpecResidueField x) (i s) = (B.fromSpecResidueField y) (j s) := by
    simpa [Scheme.Hom.comp_apply] using hs
  rw [hx, hy] at happly
  exact happly

end HodgeAtoms.Stack
