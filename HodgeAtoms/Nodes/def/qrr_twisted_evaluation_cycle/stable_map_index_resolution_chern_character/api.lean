module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import TauCeti.Algebra.Homology.EssentiallySmall
public import TauCeti.Algebra.Homology.Monoidal.Braiding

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

/-- The operation of a resolution is `ch_k(π_* f^* A) - ch_k(π_* f^* B)`. -/
@[blueprint "stable_map_index_resolution_chern_character_def"]
theorem StableMapIndexResolution.chernCharacter_def {U : StableMapUniversalCurve Y n β}
    {V : ModEt[schemeStack Y.scheme]}
    (R : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V) (k : ℕ) (m : ℤ) :
    R.chernCharacter k m =
      (dmStackChernCharacter (stableMapDMRealization Y n β) (stableMapDMRealization_dm Y n β)).1
          R.EA R.rankA R.rank_A k m -
        (dmStackChernCharacter (stableMapDMRealization Y n β) (stableMapDMRealization_dm Y n β)).1
          R.EB R.rankB R.rank_B k m := by
  rfl

end HodgeAtoms.Stack
