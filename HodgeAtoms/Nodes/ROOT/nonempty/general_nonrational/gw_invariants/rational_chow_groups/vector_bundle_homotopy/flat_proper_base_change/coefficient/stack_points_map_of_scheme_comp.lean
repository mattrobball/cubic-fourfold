module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The point map of a composite chart is the composite of the point maps:
for `t : h_T ⟶ Y`, `φ : Y ⟶ Z` and `s : T`, the image of the scheme point
of `t` at `s` under `stackPointsMap φ` is the scheme point of `t ≫ φ` at `s`.
Step of `genericChartCoarseOpenAtlasRestrict_exists`. -/
@[blueprint "stack_points_map_of_scheme_comp"]
theorem stackPointsMap_ofScheme_comp {Y Z : StackInGroupoids.{u}} {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Y) (φ : StackInGroupoids.Hom Y Z) (s : T) :
    stackPointsMap φ (StackPoints.ofScheme t s) = StackPoints.ofScheme (t.vcomp φ) s := by
  have hL : stackPointsMap φ (StackPoints.ofScheme t s) =
      (Quot.mk _
        ⟨Spec (T.residueField s),
          ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (φ.app (.mk (op (Spec (T.residueField s))))).toFunctor.obj
            ((Y.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((t.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))⟩ : StackPoints Z) := by
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    exact stackPointsMap_mk φ _ _ _
  have hR : StackPoints.ofScheme (t.vcomp φ) s =
      (Quot.mk _
        ⟨Spec (T.residueField s),
          ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (Z.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
            (((t.vcomp φ).app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))⟩ : StackPoints Z) := by
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
  rw [hL, hR]
  refine Quot.sound ⟨Spec (T.residueField s),
    ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso
      (Z.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
    (Cat.Hom.toNatIso
      (φ.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
    (Cat.Hom.toNatIso
      (Z.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _

end HodgeAtoms.Stack
