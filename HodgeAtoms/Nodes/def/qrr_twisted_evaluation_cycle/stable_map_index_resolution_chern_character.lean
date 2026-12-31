module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import Mathlib.RingTheory.PicardGroup
import TauCeti.Algebra.Homology.EssentiallySmall
import TauCeti.Algebra.Homology.Monoidal.Braiding

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- The operation `ch_k(π_* f^* A) - ch_k(π_* f^* B)` of a two-term resolution
`0 ⟶ V ⟶ A ⟶ B ⟶ 0`. -/
@[blueprint "stable_map_index_resolution_chern_character"]
def StableMapIndexResolution.chernCharacter {U : StableMapUniversalCurve Y n β}
    {V : ModEt[schemeStack Y.scheme]}
    (R : StableMapIndexResolution U (stableMapDMRealization_dm Y n β).1 V) (k : ℕ) (m : ℤ) :
    rationalChowGroup (stableMapDMRealization Y n β).X m →ₗ[ℚ]
      rationalChowGroup (stableMapDMRealization Y n β).X (m - (k : ℤ)) :=
  (dmStackChernCharacter (stableMapDMRealization Y n β) (stableMapDMRealization_dm Y n β)).1
      R.EA R.rankA R.rank_A k m -
    (dmStackChernCharacter (stableMapDMRealization Y n β) (stableMapDMRealization_dm Y n β)).1
      R.EB R.rankB R.rank_B k m

end HodgeAtoms.Stack
