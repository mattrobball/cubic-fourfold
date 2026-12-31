module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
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
/-- The Chern character operation `ch_k(Rπ_* f^* V) : CH_m(M)_ℚ ⟶ CH_{m - k}(M)_ℚ` of the index of
a finite locally free module `V` on `Y`, on the stable-map stack `M = M_{0,n}(Y, β)`: it is
`ch_k(π_* f^* A) - ch_k(π_* f^* B)` for a chosen universal curve and a chosen two-term
resolution. It does not depend on these choices. -/
@[blueprint "stable_map_index_chern_character"]
def stableMapIndexChernCharacter (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V) (k : ℕ) (m : ℤ) :
    rationalChowGroup (stableMapDMRealization Y n β).X m →ₗ[ℚ]
      rationalChowGroup (stableMapDMRealization Y n β).X (m - (k : ℤ)) :=
  (stableMapIndexResolution_nonempty (stableMapUniversalCurve_nonempty Y n β).some
    (stableMapDMRealization_dm Y n β).1 V hV).some.chernCharacter k m

end HodgeAtoms.Stack
