module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_cone_partition_and_rank
import HodgeAtoms.Nodes.Concepts.piecewise_behrend_fantechi_family_assembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_vfc_point_case
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Limits.SmallComplete
import Mathlib.Data.DFinsupp.FiniteInfinite
import Mathlib.Data.DFinsupp.Multiset
import Mathlib.Data.Nat.Upto
import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "BaseC" => Spec (CommRingCat.of ℂ)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option cleanup.letToHave false in
/-- On an abstracted stack `moduli` over `Spec ℂ` equal to the degree-`β` stable-map moduli stack,
assemble a rational Chow degree family `z` satisfying all Behrend–Fantechi virtual fundamental
class clauses from `StableMapRelativePOTData` via `stableMapConePartitionAndRank`,
`piecewiseBehrendFantechiFamily_assembly`, and `stableMapVfcPointCase`. -/
@[blueprint "stable_map_vfc_from_pot_on_slice"]
theorem stableMapVfcFromPotOnSlice
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (moduli : StackOver BaseC)
    (hModuliEq : moduli = stableMapDMRealization Y n β)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U moduli.X)
    (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (isTargetLift : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom U (schemeStack Y.scheme) → Prop)
    (hSquareEq : ∃ (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B),
      HEq p p₀ ∧
      U = twoFibreProductStack p₀ q ∧
      HEq π (TauCeti.Stack.twoFiberProduct.fst p₀ q) ∧
      HEq ρ (TauCeti.Stack.twoFiberProduct.snd p₀ q) ∧
      HEq eComm (twoFibreProductComm p₀ q) ∧
      HEq isTargetLift (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q h F))
    (hRel : Nonempty (StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) moduli p q π ρ eComm isTargetLift)) :
    ∃ z : RationalChowDegreeFamily moduli.X,
      IsVirtualFundamentalClassOnSlice Y d n β moduli p q π ρ eComm isTargetLift z :=
  Nonempty.elim hRel fun data =>
  data.valid.elim fun hLift hV =>
  hV.elim fun hCellC hV =>
  hV.elim fun hCellM hV =>
  hV.elim fun hNorm hV =>
  hV.elim fun hTraceComp hV =>
  hV.elim fun hDesc hV =>
  hV.elim fun hEiso hV =>
  hV.elim fun hPerf hV =>
  Exists.elim hV fun hbc hV =>
  Exists.elim hV fun hproj hV =>
  Exists.elim hV fun hPres hV =>
  Exists.elim hV fun eE hComm =>
  Exists.elim (stableMapConePartitionAndRank Y d n β moduli hModuliEq p q π ρ eComm
      isTargetLift hSquareEq data hbc hproj) fun ι hC1 =>
  Exists.elim hC1 fun hFin hC2 =>
  Exists.elim hC2 fun partition hC3 =>
  Exists.elim hC3 fun hPiece hC4 =>
  Exists.elim hC4 fun hProper hForAllPOT =>
  let _ : Fintype ι := hFin
  Exists.elim (hForAllPOT data.pot ⟨hPres, eE, hComm⟩) fun r₁₀ hR1 =>
  Exists.elim hR1 fun r₀₀ hR2 =>
  Exists.elim hR2 fun potPiece₀ hR3 =>
  Exists.elim hR3 fun hCone₀ hSpec₀ =>
  Exists.elim (piecewiseBehrendFantechiFamily_assembly ⟨data.hM, data.hSep, data.hFT⟩ data.hB_dim
      p data.pOver data.hpOver _ _ _
      ((d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β)
      data.pot hPres eE hComm partition hPiece hProper r₁₀ r₀₀ potPiece₀ hCone₀ hSpec₀)
    fun z hZ =>
  hZ.elim fun hzIndep hZ =>
  hZ.elim fun hzOut hZ =>
  hZ.elim fun hzNeg hzEmp =>
  ⟨z, data.hM, data.hSep, data.hFT, data.hU, data.hB, data.hC, data.h, data.b, data.F,
    data.eF, data.hp, data.hρ, data.tr, data.system, data.hc, data.hB_dim, data.pOver,
    data.hpOver, hLift, hCellC, hCellM, hNorm, hTraceComp, hDesc,
    hEiso, hPerf, data.a, data.a', data.aS, hbc, hproj,
    ⟨data.pot, hPres, eE, hComm⟩,
    ι, hFin, partition, hPiece, hProper, hForAllPOT, hzIndep, hzOut, hzNeg, hzEmp,
    fun hYiso hn3 hβ0 =>
      let hPt := stableMapVfcPointCase Y n β hYiso hn3 hβ0
        moduli hModuliEq p q π ρ eComm isTargetLift hSquareEq data
        partition hPiece hProper r₁₀ r₀₀ potPiece₀ hCone₀ (fun i => (hSpec₀ i).1)
      let hzEq := hzIndep ι partition hPiece hProper data.pot ⟨hPres, eE, hComm⟩
        r₁₀ r₀₀ potPiece₀ hCone₀ (fun i => (hSpec₀ i).1)
      ⟨hPt.1, hPt.2.1, (hzEq 0).symm ▸ hPt.2.2.1, fun k hk => (hzEq k).trans (hPt.2.2.2 k hk)⟩⟩

end HodgeAtoms.Stack
