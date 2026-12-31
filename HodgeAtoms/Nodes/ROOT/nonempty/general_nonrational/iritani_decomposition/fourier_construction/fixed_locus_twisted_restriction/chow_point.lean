module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.def.chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.def.chow.equivariant_chow_homological_restriction.flatness.atlas_lft
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.atlas_point_bridge
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_virtual
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero rational Chow class gives a point over the complex base. -/
theorem bigJFixed_chow_point {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    {k : ℤ} {z : rationalChowGroup G.X k} (hz : z ≠ 0) :
    ∃ x : G.X.toSchPseudofunctor.obj ⟨op S⟩, G.str x = 𝟙 S := by
  have hg : Nonempty (GeometricPoint G.X) := by
    by_contra h
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint G.X h
    exact hz ((rationalChowGroup_subsingleton_of_isEmpty G.X k).elim _ _)
  obtain ⟨g⟩ := hg
  obtain ⟨A⟩ := hG.1.isAlgebraicStack.nonempty_smoothAtlas
  have hft : LocallyOfFiniteType (G.atlasStr A) :=
    atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hG.2.2 A
  have : Nonempty A.U := nonempty_of_surjective_atlas A.map A.isSurjective g.point
  have : JacobsonSpace A.U := LocallyOfFiniteType.jacobsonSpace (G.atlasStr A)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := A.U) (Z := Set.univ)
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  let v := (A.map.app ⟨op S⟩).toFunctor.obj
    (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨pointOfClosedPoint (G.atlasStr A) x hx⟩⟩)
  refine ⟨v, ?_⟩
  exact (Stack.StacksBridge.str_atlasMap G A S
    (pointOfClosedPoint (G.atlasStr A) x hx)).trans
    (pointOfClosedPoint_comp (G.atlasStr A) x hx)

end HodgeAtoms
