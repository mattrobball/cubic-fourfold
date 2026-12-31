module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.transfer_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.comparison_elim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The chosen universal curve and its moduli stack have compact spaces of points
and quasi-compact quasi-separated diagonals. -/
theorem bigJFixed_prestable_compact {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (B : PrestableTheory Y n β) :
    let Z := twoFibreProductStack B.p B.q
    let W := stableMapDMRealization Y n β
    @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology Z) ∧
    @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology W.X) ∧
    dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal Z ∧
    dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal W.X := by
  intro Z W
  have hm : IsSeparatedDMFiniteType W := stableMapDMRealization_dm Y n β
  suffices h : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology Z) ∧
      dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal Z from
    ⟨h.1, isSeparatedDMFiniteType_compactSpace hm, h.2,
      isSeparatedDMFiniteType_hasQcqsDiagonal hm⟩
  let P := fun {D E : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X D)
      (q : StackInGroupoids.Hom E D) =>
    ¬ (@CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack p q)) ∧
      dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (twoFibreProductStack p q))
  by_contra hn
  have hb := B.universal (@P) hn
  have hc := stableMapUniversalSquareWith_transfer_of_extra
    (Q := fun {_ _} p q _ _ _ => P p q)
    (fun _ _ _ _ _ hp _ _ _ _ _ _ _ _ _ => hp) hb
  have hg := stableMapUniversalSquareWith_geometry_of_pred hc
  have he := stableMapUniversalSquareWith_elimComparison (Q := fun {_ _} _ _ => False)
    hg (fun _ _ _ _ _ h _ => h.1 ⟨h.2.1, h.2.2.1⟩)
  exact stableMapUniversalSquareWith_extra_elim _ he (fun _ _ h => h)

end HodgeAtoms.Stack
