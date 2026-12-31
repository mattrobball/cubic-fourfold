module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Scheme points are unchanged by a modification: if `f` and `g` are related by
a modification, their scheme points at any point agree.
Step of `genericChartCoarseOpenAtlasRestrict_exists`. -/
@[blueprint "stack_points_of_scheme_eq_of_modification"]
theorem StackPoints.ofScheme_eq_of_modification {T : Scheme.{u}} {Y : StackInGroupoids.{u}}
    {f g : StackInGroupoids.Hom (schemeStack T) Y}
    (h : Pseudofunctor.StrongTrans.Modification f g) (s : T) :
    StackPoints.ofScheme f s = StackPoints.ofScheme g s := by
  have hof {x y : Y.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
      StackPoints.ofObj x s = StackPoints.ofObj y s := by
    rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
        (Y.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      ((Y.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e) ≪≫
      (Cat.Hom.toNatIso
        (Y.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _
  rw [StackPoints.ofScheme_eq_ofObj f s, StackPoints.ofScheme_eq_ofObj g s]
  exact hof (asIso ((h.app (.mk (op T))).toNatTrans.app
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))

end HodgeAtoms.Stack
