module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair
public import HodgeAtoms.Nodes.«def».qrr_flow.commute_psi
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character
import all HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair
import all HodgeAtoms.Nodes.«def».qrr_flow.index_pair
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_psi_power_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack SchemeEtaleZariski

variable (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))

/-- In total Chow the virtual family is concentrated in its expected dimension. -/
theorem qrrFlowVirtualClass_lof :
    let D := gwVirtualDimension F n β
    (virtualFundamentalClass F n β).classes =
      DirectSum.lof ℚ ℤ (fun m => rationalChowGroup (stableMapDMRealization F n β).X m)
        D (virtualFundamentalClass F n β D) := by
  intro D
  apply DirectSum.ext_component ℚ
  intro m
  by_cases hm : m = D
  · subst m
    rw [DirectSum.component.lof_self]
    rfl
  change virtualFundamentalClass F n β m = (DirectSum.lof ℚ ℤ
    (fun d => rationalChowGroup (stableMapDMRealization F n β).X d) D
    (virtualFundamentalClass F n β D)) m
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hm]
  apply virtualFundamentalClass_expectedSupport
  let d := (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose
  let : SmoothOfRelativeDimension d F.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose_spec
  exact fun h => hm (h.trans (gwVirtualDimension_eq F d n β).symm)

/-- The full descendant product is homogeneous of the sum of the exponents. -/
theorem qrrFlowDescendant_lof (b : Fin n → ℕ) :
    let D := gwVirtualDimension F n β
    let H := fun m => rationalChowGroup (stableMapDMRealization F n β).X m
    let P := ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
    let x := P (virtualFundamentalClass F n β).classes
    let m := D - ∑ i, (b i : ℤ)
    DirectSum.lof ℚ ℤ H m (DirectSum.component ℚ ℤ H m x) = x := by
  intro D H P x m
  have hp (l : List (Fin n)) :
      ∃ y : H (D - (l.map fun i => (b i : ℤ)).sum),
        (l.map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
          (virtualFundamentalClass F n β).classes = DirectSum.lof ℚ ℤ H _ y := by
    induction l with
    | nil =>
      rw [show D - (([] : List (Fin n)).map fun i => (b i : ℤ)).sum = D by simp]
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply]
      exact ⟨_, qrrFlowVirtualClass_lof F n β⟩
    | cons i l ih =>
      obtain ⟨y, hy⟩ := ih
      rw [show D - ((i :: l).map fun i => (b i : ℤ)).sum =
        D - (l.map fun i => (b i : ℤ)).sum - (b i : ℤ) by
          rw [List.map_cons, List.sum_cons, add_comm, sub_sub]]
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hy]
      exact ⟨_, stableMapPsiPowerTotal_lof F n β i (b i) _ y⟩
  have h := hp (List.finRange n)
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange] at h
  obtain ⟨y, hy⟩ := h
  change x = DirectSum.lof ℚ ℤ H m y at hy
  rw [hy, DirectSum.component.lof_self]

/-- Remove the descendant projection before testing the virtual class. -/
theorem qrrFlowIndexPairing_virtual (b : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (j : ℕ)
    (A : Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization F n β).X m)) :
    qrrFlowIndexPairing F n β b a j A =
      qrrFlowVirtualPairing F n β b a j A (virtualFundamentalClass F n β).classes := by
  have hx := qrrFlowDescendant_lof F n β b
  dsimp only at hx
  rw [qrrFlowVirtualClass_lof] at hx
  conv_rhs => rw [qrrFlowVirtualClass_lof]
  unfold qrrFlowIndexPairing qrrFlowVirtualPairing
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  rw [hx]

/-- Move a single series factor all the way to the virtual class and compute it
with any index resolution, as required by nodal GRR. -/
theorem qrrFlowVirtualPairing_insert (b : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (j : ℕ)
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme) (α : W) (k : ℕ) (hk : k ≠ 0)
    (A : flowTwistAlgebra n β W V)
    (U : StableMapUniversalCurve F n β)
    (R : StableMapIndexResolution U (stableMapDMRealization_dm F n β).1
      ((normalChartEtaleModule F.scheme).obj (V α).obj)) :
    let H := fun m => rationalChowGroup (stableMapDMRealization F n β).X m
    let ch := DirectSum.toModule ℚ ℤ (DirectSum ℤ H) fun m =>
      (DirectSum.lof ℚ ℤ H (m - (k : ℤ))).comp (R.chernCharacter k m)
    qrrFlowIndexPairing F n β b a j (PowerSeries.coeff k (flowTwistSeries n β W V α) * A).val =
      QRR.twistParameter α k * qrrFlowVirtualPairing F n β b a j A.val
        (ch (virtualFundamentalClass F n β).classes) := by
  intro H ch
  let L := stableMapIndexChernCharacterTotal n β
    ((normalChartEtaleModule F.scheme).obj (V α).obj)
    (zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) k
  let t := (-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k
  have ht : (t : ℂ) = QRR.twistParameter α k := by
    simp [t, QRR.twistParameter, hk, inv_pow]
  have he : (PowerSeries.coeff k (flowTwistSeries n β W V α)).val = t • L := by
    rw [flowTwistSeries, PowerSeries.coeff_mk, ite_eq_right hk]
    rfl
  have hch : L = ch := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro x
    dsimp only [L, ch, LinearMap.comp_apply]
    rw [stableMapIndexChernCharacterTotal_lof, DirectSum.toModule_lof, LinearMap.comp_apply,
      stableMapIndexChernCharacter_eq U _ _ R]
  let P := ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
  have hc : Commute L P := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact stableMapIndexChernCharacterTotal_commute_psi F n β (V α) k i (b i)
  have hmul (X : flowTwistAlgebra n β W V) : (A * X).val = A.val * X.val := rfl
  rw [mul_comm _ A, hmul, he, mul_smul_comm, map_smul, Rat.smul_def, ht,
    qrrFlowIndexPairing_virtual, ← hch]
  have hp (x : DirectSum ℤ H) : L (P x) = P (L x) := DFunLike.congr_fun hc.eq x
  unfold qrrFlowVirtualPairing
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Module.End.mul_apply]
  rw [hp]

end HodgeAtoms
