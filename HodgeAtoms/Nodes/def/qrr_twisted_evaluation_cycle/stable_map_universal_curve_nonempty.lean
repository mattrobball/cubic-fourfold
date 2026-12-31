module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stable_map_universal_square_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The universal curve with its universal map exists, by the universal square of the stable-map
stack. -/
@[blueprint "stable_map_universal_curve_nonempty"]
theorem stableMapUniversalCurve_nonempty (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    Nonempty (StableMapUniversalCurve Y n β) := by
  have h := stableMapUniversalSquareGeometryData Y n β
  rw [stableMapUniversalSquareWith_eq] at h
  rcases h with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    _, _, _, _, _, _, _, _, _, _, _, hGeometry⟩
  rcases hGeometry with ⟨_, hU, _, _, h, F, hLift, _, _, hπ, hFlat, hFibre⟩
  exact ⟨⟨_, _, _, _, h, F, hLift, hU, hπ, hFlat, hFibre⟩⟩

end HodgeAtoms.Stack
