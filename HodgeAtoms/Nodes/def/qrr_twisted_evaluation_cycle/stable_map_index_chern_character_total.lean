module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.CategoryTheory.Sites.CommRingCat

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

variable (n β) in
/-- The index operation `ch_k(Rπ_* f^* V)` as an endomorphism of `⨁_m CH_m(M)_ℚ`: on the summand
`CH_m(M)_ℚ` it is `ch_k(Rπ_* f^* V)` followed by the inclusion of `CH_{m - k}(M)_ℚ`. -/
@[blueprint "stable_map_index_chern_character_total"]
def stableMapIndexChernCharacterTotal (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) (k : ℕ) :
    Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m) :=
  DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d)
      (m - (k : ℤ))).comp (stableMapIndexChernCharacter n β V hV k m)

end HodgeAtoms.Stack
