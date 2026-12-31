module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair
public import HodgeAtoms.Nodes.«def».qrr_flow.commute_psi
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
import all HodgeAtoms.Nodes.«def».qrr_flow.index_pair
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class

import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack SchemeEtaleZariski

variable (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))

/-- A test in negative dimension vanishes, regardless of the endomorphism. -/
theorem qrrFlowIndexPairing_negative (b : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (p : ℕ)
    (hp : gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (p : ℤ) < 0)
    (A : Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization F n β).X m)) :
    qrrFlowIndexPairing F n β b a p A = 0 := by
  let T := schemePower F.over n
  have h := schemePower_projective_integral F n
  let : AlgebraicGeometry.IsIntegral T.left := h.1
  let : IsLocallyNoetherian T.left := h.2.1
  let : IsProjective T.hom := h.2.2.1
  let : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) := h.2.2.2.1
  have hz (k : ℤ) (hk : k < 0) (x : TensorProduct ℤ ℚ (Chow.ChowGroup T.left k)) :
      projectiveCycleClassTotal T k x = 0 := by
    cases k with
    | ofNat m => exact absurd hk (not_lt.mpr (Int.natCast_nonneg m))
    | negSucc m => exact (projectiveCycleClassTotal_apply T).2 _ _
  unfold qrrFlowIndexPairing
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hz _ hp, map_zero]

/-- Pull a positive inverse weight out as a scalar and move the corresponding
index Chern character onto the virtual class. This includes degrees outside
the truncation range of the evaluation cycle. -/
theorem qrrFlowGRRInsertion (b : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (p : ℕ)
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme) (α : W) (k : ℕ) (hk : k ≠ 0)
    (A : flowTwistAlgebra n β W V) :
    let L := stableMapIndexChernCharacterTotal n β
      ((normalChartEtaleModule F.scheme).obj (V α).obj)
      (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) k
    (if p ≤ (gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat then
      qrrFlowIndexPairing F n β b a p (PowerSeries.coeff k (flowTwistSeries n β W V α) * A).val
     else 0) =
      QRR.twistParameter α k * qrrFlowVirtualPairing F n β b a p A.val
        (L (virtualFundamentalClass F n β).classes) := by
  intro L
  have uncut (B : Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup
      (stableMapDMRealization F n β).X m)) :
      (if p ≤ (gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat then
        qrrFlowIndexPairing F n β b a p B else 0) =
        qrrFlowIndexPairing F n β b a p B := by
    split
    · rfl
    · exact (qrrFlowIndexPairing_negative F n β b a p (by omega) B).symm
  rw [uncut]
  obtain ⟨U⟩ := stableMapUniversalCurve_nonempty F n β
  obtain ⟨R⟩ := stableMapIndexResolution_nonempty U (stableMapDMRealization_dm F n β).1 _
    (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α))
  rw [qrrFlowVirtualPairing_insert F n β b a p V α k hk A U R]
  let H := fun m => rationalChowGroup (stableMapDMRealization F n β).X m
  let ch := DirectSum.toModule ℚ ℤ (DirectSum ℤ H) fun m =>
      (DirectSum.lof ℚ ℤ H (m - (k : ℤ))).comp (R.chernCharacter k m)
  have hch : L = ch := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro x
    dsimp only [L, ch, LinearMap.comp_apply]
    rw [stableMapIndexChernCharacterTotal_lof, DirectSum.toModule_lof, LinearMap.comp_apply,
      stableMapIndexChernCharacter_eq U _ _ R]
  rw [hch]

end HodgeAtoms
