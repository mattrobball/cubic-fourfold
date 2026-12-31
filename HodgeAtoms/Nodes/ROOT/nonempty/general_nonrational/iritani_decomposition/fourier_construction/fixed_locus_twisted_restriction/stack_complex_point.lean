module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.atlas_point_bridge
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A nonempty Deligne-Mumford stack of finite type over the complex numbers has a point over the
identity of the base. -/
@[blueprint "HodgeAtoms.stack_exists_complexPoint"]
theorem stack_exists_complexPoint (G : StackOver S) (hG : IsSeparatedDMFiniteType G)
    (u : G.X.toSchPseudofunctor.obj ⟨op S⟩) :
    ∃ v : G.X.toSchPseudofunctor.obj ⟨op S⟩,
      ((G.toBase.app ⟨op S⟩).toFunctor.obj v).down.as = 𝟙 S := by
  obtain ⟨A⟩ := hG.1.isAlgebraicStack.nonempty_smoothAtlas
  have hft : LocallyOfFiniteType (G.atlasStr A) :=
    atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hG.2.2 A
  obtain ⟨a₀, -⟩ := A.lift_geometricPoint ℂ u
  haveI : Nonempty A.U := ⟨a₀ (IsLocalRing.closedPoint ℂ)⟩
  haveI : JacobsonSpace A.U := LocallyOfFiniteType.jacobsonSpace (G.atlasStr A)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := A.U) (Z := Set.univ)
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  refine ⟨(A.map.app ⟨op S⟩).toFunctor.obj
    (show ULift.{1} (Discrete (S ⟶ A.U)) from
      ⟨⟨pointOfClosedPoint (G.atlasStr A) x hx⟩⟩), ?_⟩
  exact (Stack.StacksBridge.str_atlasMap G A S
    (pointOfClosedPoint (G.atlasStr A) x hx)).trans
    (pointOfClosedPoint_comp (G.atlasStr A) x hx)

end HodgeAtoms
