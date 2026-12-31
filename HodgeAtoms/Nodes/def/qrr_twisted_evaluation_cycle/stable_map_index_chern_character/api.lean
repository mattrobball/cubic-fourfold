module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character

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

/-- The index operations of `V` are the operations of one two-term resolution of `V`. -/
theorem stableMapIndexChernCharacter_exists_resolution (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) :
    ∃ (U : StableMapUniversalCurve Y n β)
      (R : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V),
      ∀ (k : ℕ) (m : ℤ), stableMapIndexChernCharacter n β V hV k m = R.chernCharacter k m :=
  ⟨_, _, fun _ _ => rfl⟩

/-- Unfolding equation for `stableMapIndexChernCharacter`: it is the Chern character operation
of the chosen two-term resolution of the chosen universal curve. -/
@[blueprint "stable_map_index_chern_character_def"]
theorem stableMapIndexChernCharacter_def (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) (k : ℕ) (m : ℤ) :
    stableMapIndexChernCharacter n β V hV k m =
      (stableMapIndexResolution_nonempty (stableMapUniversalCurve_nonempty Y n β).some
        (stableMapDMRealization_dm Y n β).1 V hV).some.chernCharacter k m := by
  rfl

end HodgeAtoms.Stack
