module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.etale_target_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_finite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- Every finite locally free module on `Y` has a two-term resolution of its index. -/
@[blueprint "stable_map_index_resolution_nonempty"]
theorem stableMapIndexResolution_nonempty (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) :
    Nonempty (StableMapIndexResolution U hM V) := by
  obtain ⟨A, B, a, b, w, hse, hA, hB, hgA, hgB⟩ := exists_etale_target_resolution Y V hV
  obtain ⟨rA, EA, hrA, iA⟩ := exists_pushPull_generated_representation U hM A hA hgA
    (isFiniteLocallyFree_pushPull U hM A hA hgA)
  obtain ⟨rB, EB, hrB, iB⟩ := exists_pushPull_generated_representation U hM B hB hgB
    (isFiniteLocallyFree_pushPull U hM B hB hgB)
  exact ⟨⟨A, B, a, b, w, hse, hA, hB, hgA, hgB, EA, EB, iA, iB, rA, rB, hrA, hrB⟩⟩

end HodgeAtoms.Stack
