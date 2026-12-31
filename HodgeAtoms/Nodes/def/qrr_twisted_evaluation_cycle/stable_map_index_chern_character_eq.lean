module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_push_pull_eq
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character_independent
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api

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

/-- The index operation is computed by every universal curve and every two-term resolution. -/
@[blueprint "stable_map_index_chern_character_eq"]
theorem stableMapIndexChernCharacter_eq (U : StableMapUniversalCurve Y n β)
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (R : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V) (k : ℕ) (m : ℤ) :
    stableMapIndexChernCharacter n β V hV k m = R.chernCharacter k m := by
  let U₀ : StableMapUniversalCurve Y n β := (stableMapUniversalCurve_nonempty Y n β).some
  let R₀ : StableMapIndexResolution U₀ (stableMapDMRealization_dm Y n β).1 V :=
    (stableMapIndexResolution_nonempty U₀ (stableMapDMRealization_dm Y n β).1 V hV).some
  rw [stableMapIndexChernCharacter_def n β V hV k m]
  change R₀.chernCharacter k m = R.chernCharacter k m
  obtain ⟨eA⟩ := stableMapIndexPushPull_eq U R.A
  obtain ⟨eB⟩ := stableMapIndexPushPull_eq U R.B
  let R' : StableMapIndexResolution U₀ (stableMapDMRealization_dm Y n β).1 V :=
    { R with
      represents_A := Nonempty.map (fun e => e ≪≫ eA) R.represents_A
      represents_B := Nonempty.map (fun e => e ≪≫ eB) R.represents_B }
  have h := stableMapIndexResolutionChernCharacter_independent U₀ V R' R₀ k m
  rw [← h]
  rw [StableMapIndexResolution.chernCharacter_def,
    StableMapIndexResolution.chernCharacter_def]

end HodgeAtoms.Stack
