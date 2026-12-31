module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api.stable_map_universal_square_comparison_to_extra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.universal_square_base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Retain the nodal charts when extracting the universal curve from the comparison square. -/
theorem exists_stableMapUniversalCurve_nodal (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    ∃ U : StableMapUniversalCurve Y n β, hasAffineNodalSchemeCharts U.proj := by
  have h := stableMapUniversalSquareComparisonToExtra
    (P := fun {B C} p q h iU eAbs =>
      cotangentObstructionComparisonBaseDataOnSquare Y n β p q h iU eAbs)
    (Q := fun {_ _} _ _ =>
      ∃ U : StableMapUniversalCurve Y n β, hasAffineNodalSchemeCharts U.proj)
    (by
      intro B C p q h iU eAbs hP
      rw [cotangentObstructionComparisonBaseDataOnSquare_iff] at hP
      rcases hP with ⟨hM, hU, _, _, _, F, _, _, _, _, _, hc, _, hLift, _⟩
      obtain ⟨hp, hflat⟩ :=
        nodalSchemeCharts_proper_flat_fp (TauCeti.Stack.twoFiberProduct.fst p q) hU hM hc
      have hf := universalStableMapLift_genusZeroFibres Y n β p q hM hU h F hLift hc
      exact ⟨⟨_, _, p, q, h, F, hLift, hU, hp, hflat, hf⟩, hc⟩)
    (cotangentObstructionComparisonUniversalSquareBaseData Y n β)
  exact stableMapUniversalSquareWith_extra_elim _ h fun _ _ hQ => hQ

end HodgeAtoms.Stack
