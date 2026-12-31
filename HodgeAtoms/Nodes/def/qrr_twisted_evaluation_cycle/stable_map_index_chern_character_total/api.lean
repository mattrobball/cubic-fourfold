module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character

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

/-- On the summand of degree `m` the total index operation is the index operation of degree `m`. -/
theorem stableMapIndexChernCharacterTotal_lof (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) (k : ℕ) (m : ℤ)
    (γ : rationalChowGroup (stableMapDMRealization Y n β).X m) :
    stableMapIndexChernCharacterTotal n β V hV k
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
        (m - (k : ℤ)) (stableMapIndexChernCharacter n β V hV k m γ) := by
  simp [stableMapIndexChernCharacterTotal, DirectSum.toModule_lof]

end HodgeAtoms.Stack
