module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.AlgebraicGeometry.OpenImmersion

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The map on points of a presheaf open immersion from a scheme is injective.
Step of `genericChartCoarseOpenAtlasRestrict_exists`. -/
@[blueprint "points_map_injective_open_immersion_presheaf"]
theorem pointsMap_injective_of_presheaf_isOpenImmersion {B : Scheme.{u}}
    {M : SchemePresheaf.{u}} {j : yoneda.obj B ⟶ M}
    (hj : (@IsOpenImmersion).presheaf j) :
    Function.Injective (Points.map j) := by
  intro p q hpq
  obtain ⟨a, rfl⟩ := Points.exists_rep p
  obtain ⟨b, rfl⟩ := Points.exists_rep q
  have hj_mono : Mono j :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone (fun _ _ f hf => by
        have : IsOpenImmersion f := hf
        exact inferInstance) _ hj)
  haveI : Mono j := hj_mono
  obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := M)
    (a := ⟨a.S, a.isSpecOfField, j.app _ a.x⟩)
    (b := ⟨b.S, b.isSpecOfField, j.app _ b.x⟩)).1 (by
      simpa only [Points.map_mk] using hpq)
  have hEq : j.app (op L) ((yoneda.obj B).map i.op a.x) =
      j.app (op L) ((yoneda.obj B).map k.op b.x) := by
    calc j.app (op L) ((yoneda.obj B).map i.op a.x)
        = M.map i.op (j.app (op a.S) a.x) := by
          simpa using (j.naturality_apply i.op a.x)
      _ = M.map k.op (j.app (op b.S) b.x) := he
      _ = j.app (op L) ((yoneda.obj B).map k.op b.x) := by
          simpa using (j.naturality_apply k.op b.x).symm
  have hmor : (yoneda.obj B).map i.op a.x = (yoneda.obj B).map k.op b.x :=
    (CategoryTheory.mono_iff_injective (j.app (op L))).1 inferInstance hEq
  exact (points_mk_eq_iff (X := yoneda.obj B) (a := a) (b := b)).2 ⟨L, hL, i, k, hmor⟩

end HodgeAtoms.Stack
