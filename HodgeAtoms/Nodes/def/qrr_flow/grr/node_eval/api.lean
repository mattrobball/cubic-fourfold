module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_product
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.matched_flow
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_weight
import HodgeAtoms.Nodes.«def».qrr_flow.grr.change_coeff
import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import Mathlib.LinearAlgebra.Multilinear.Curry
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.model
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api
public noncomputable section
open AlgebraicTopology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "Tw" => qrrFlowTwistingOperationTotal
local notation "BC" => qrrFlowGRRBranchClass
local notation "NC" => qrrFlowGRRNodeCap
local notation "NP" => qrrFlowGRRNodePowers
local notation "NW" => qrrFlowGRRNodeWeight
local notation "EI" => qrrFlowGRREvalImage
local notation "Idx" => qrrFlowGRRWeightedIndex
local notation "SM" => stableMapDMRealization
local notation "Homog" F:arg n:arg β:arg k:arg =>
  DirectSum.summand ℚ (fun d => rationalChowGroup (StackOver.X (stableMapDMRealization F n β)) d) k

local notation "EP" => qrrFlowEvaluationPairing


theorem qrrFlowGRRNodeFunctional (F : SmoothProjectiveComplexVariety)
    (n : ℕ) (β : H₂(F)) (a : Fin n → CohomologyRing F) (k : ℤ)
    (x : CH[SM F (n+1) β]) :
    ∃ E : CohomologyRing F →ₗ[ℂ] ℂ, ∀ t, E t =
      EP F (n+1) β (Fin.cons (α := fun _ => CohomologyRing F) t a) k x := by
  let : AlgebraicGeometry.IsIntegral (schemePower F.over (n+1)).left :=
    (schemePower_projective_integral F _).1
  let : IsLocallyNoetherian (schemePower F.over (n+1)).left :=
    (schemePower_projective_integral F _).2.1
  let : IsProjective (schemePower F.over (n+1)).hom :=
    (schemePower_projective_integral F _).2.2.1
  let : LocallyOfFiniteType ((schemePower F.over (n+1)).left ↘ Spec (.of ℂ)) :=
    (schemePower_projective_integral F _).2.2.2.1
  obtain ⟨R,hR,_⟩ := qrrFlowGRRExternalTest F (n+1)
    (projectiveCycleClassTotal (schemePower F.over (n+1)) k (EI F (n+1) β k x))
  refine ⟨{ toFun := fun t => R.curryLeft t a
            map_add' := by intros; rw [map_add]; rfl
            map_smul' := by intros; rw [map_smul]; rfl }, fun t => ?_⟩
  exact (hR (Fin.cons (α := fun _ => CohomologyRing F) t a)).trans (qrrFlowGRREvalImage_pair F _ β k x _)

theorem qrrFlowGRRNodeWeightTest (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (β : H₂(F)) (k : ℕ) (hk : 0 < k) (d : ℤ)
    (x : CH[SM F (n+1) β]) (t : CohomologyRing F) (a : Fin n → CohomologyRing F) :
    EP F (n+1) β (Fin.cons (α := fun _ => CohomologyRing F) t a) (d - k) (NW F (n+1) β 0 V k x) =
      EP F (n+1) β (Fin.cons (α := fun _ => CohomologyRing F) ((twistExponent F V).coeff k * t) a) d x := by
  have he : (twistExponent F V).coeff k =
      ∑ α : W, twistParameter α k • bundleChernCharacter F (V α) k := by
    by_cases h : k ≤ TopologicalSpace.dim F.over.left
    · exact twistExponent_coeff_le F V hW k h
    have hdim : 2 * TopologicalSpace.dim F.over.left < 2 * k := by omega
    rw [cohomology_eq_zero F (2*k) hdim _ (twistExponent_coeff_mem F V k)]
    symm
    exact Finset.sum_eq_zero fun α _ => by
      rw [cohomology_eq_zero F (2*k) hdim _ (bundleChernCharacter_mem F (V α) k), smul_zero]
  obtain ⟨L,hL⟩ := qrrFlowGRRNodeFunctional F n β a d x
  rw [← hL, he, Finset.sum_mul, map_sum]
  simp only [qrrFlowGRRNodeWeight, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun α _ => ?_
  let h := qrrFlowZero_model F (V α)
  let E := h.choose
  let g := h.choose_spec.choose
  have hr := h.choose_spec.choose_spec.1
  have hV := h.choose_spec.choose_spec.2.1
  obtain ⟨e⟩ := h.choose_spec.choose_spec.2.2
  have H := qrrFlowGRREvalCharacter F (n+1) β 0 (V α) k E g hr hV e
    (Fin.cons (α := fun _ => CohomologyRing F) t a) d x
  have comm : t * bundleChernCharacter F (V α) k = bundleChernCharacter F (V α) k * t := by
    rw [bundleChernCharacter_def]
    exact (ordinaryCohomologyRing_commute_of_even (ComplexPoint F.over) (even_two_mul k) _ _).eq
  have hu : Function.update (Fin.cons (α := fun _ => CohomologyRing F) t a) 0
      ((Fin.cons (α := fun _ => CohomologyRing F) t a) 0 * bundleChernCharacter F (V α) k) =
      Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F (V α) k * t) a := by
    funext z
    cases z using Fin.cases <;> simp [comm]
  rw [hu] at H
  rw [smul_mul_assoc, map_smul, hL, Rat.smul_def]
  have hs : (((-1 : ℚ)^k * ((k-1).factorial : ℚ) * ((α : ℤ) : ℚ)⁻¹ ^ k : ℚ) : ℂ) =
      twistParameter α k := by
    rw [twistParameter_rational, ite_eq_right hk.ne']
  rw [hs]
  exact congrArg (fun z : ℂ => twistParameter α k • z) H

theorem qrrFlowGRRNodePowersTest (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (β : H₂(F)) (d : ℤ) (x : CH[SM F (n+1) β])
    (a : Fin n → CohomologyRing F) (u v : ℕ) (t : CohomologyRing F) :
    EP F (n+1) β (Fin.cons (α := fun _ => CohomologyRing F) t a) (d - v) (NP (NW F (n+1) β 0 V) x u v) =
      EP F (n+1) β (Fin.cons (α := fun _ => CohomologyRing F) (((twistExponent F V)^u).coeff v * t) a) d x := by
  obtain ⟨E,hE⟩ := qrrFlowGRRNodeFunctional F n β a d x
  induction u generalizing v t with
  | zero =>
    rw [qrrFlowGRRNodePowers, pow_zero, Polynomial.coeff_one]
    by_cases hv : v = 0
    · subst v; simp
    · rw [← hE]
      simp [hv]
  | succ u ih =>
    rw [qrrFlowGRRNodePowers, map_sum, ← hE, pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
    simp only [Nat.succ_sub_one]
    have he : (twistExponent F V).coeff 0 = 0 := by
      rw [twistExponent_coeff_le F V hW 0 (Nat.zero_le _)]
      simp [twistParameter_rational]
    rw [Finset.sum_mul, map_sum]
    symm
    refine Eq.trans (Finset.sum_subset (s₁ := Finset.Icc 1 v) (s₂ := Finset.range (v+1))
      (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
      (f := fun k => E (((twistExponent F V ^ u).coeff (v-k) *
        (twistExponent F V).coeff (v-(v-k))) * t)) ?_).symm ?_
    · intro k hk hn
      simp only [Finset.mem_range, Finset.mem_Icc] at hk hn
      have : k = 0 := by omega
      simp [this, he]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      rw [show v-(v-k) = k by omega, mul_assoc, hE, ← ih, show d - (v : ℤ) =
        d - ((v-k : ℕ) : ℤ) - (k : ℤ) by omega, qrrFlowGRRNodeWeightTest F hW V n β k hk'.1]

theorem qrrFlowGRRNodeHomogeneous (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (β : H₂(F)) (b : Fin (n+1) → ℕ) (l : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (g : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = g)
    :
    let N := NW F (n+1) β 0 V
    let Y := fun j t : ℕ => ((Tw (n+1) β W hW V t).coeff j).val
    let y := NC F (n+1) β 0 E g hr l (BC F (n+1) β b)
    let d := fun v h : ℕ => gwVirtualDimension F (n+1) β - (∑ t, b t : ℕ) - h - l - v
    ∀ u v i h, Y i h (NP N y u v) ∈ Homog F (n+1) β (d v h) := by
  intro N Y y d u v i h
  have cap (G : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
      (hG : ∀ x t, (G.pullback x).rank t = r) (k : ℕ) (m : ℤ) (z : CH[SM F (n+1) β])
      (hz : Y i h z ∈ Homog F (n+1) β m) :
      Y i h (NC F (n+1) β 0 G r hG k z) ∈ Homog F (n+1) β (m-k) := by
    have hc : Y i h (NC F (n+1) β 0 G r hG k z) =
        NC F (n+1) β 0 G r hG k (Y i h z) := by
      unfold qrrFlowGRRNodeCap
      exact (qrrFlowGRRTwistCharacter F (n+1) β hW V i h _ _ _ k z).symm
    rw [hc]
    obtain ⟨w,hw⟩ := DirectSum.mem_summand.mp hz
    rw [← hw, qrrFlowGRRNodeCap, ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof,
      LinearMap.comp_apply]
    exact DirectSum.lof_mem_summand _ _
  induction u generalizing v with
  | zero =>
    rw [qrrFlowGRRNodePowers]
    split
    · subst v
      simp only [d, Nat.cast_zero, sub_zero]
      exact cap E g hr l _ _ (qrrFlowGRRBranchDegree F hW V (n+1) β b i h)
    · rw [map_zero]; exact Submodule.zero_mem _
  | succ u ih =>
    rw [qrrFlowGRRNodePowers, map_sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hd : d v h = d (v-k) h - k := by
      have := (Finset.mem_Icc.mp hk).2
      dsimp only [d]
      omega
    rw [hd]
    change Y i h (NW F (n+1) β 0 V k (NP N y u (v-k))) ∈ _
    simp only [qrrFlowGRRNodeWeight, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
    exact cap _ _ _ k _ _ (ih (v-k))

theorem qrrFlowGRRNodeEval (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (β : H₂(F)) (b : Fin (n+1) → ℕ) (α : W) (l : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (g : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = g) (hV : ∀ x, (V α).rank x = g)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj (V α).obj)
    :
    let N := NW F (n+1) β 0 V
    let Y := fun j t : ℕ => ((Tw (n+1) β W hW V t).coeff j).val
    let y := NC F (n+1) β 0 E g hr l (BC F (n+1) β b)
    let d := fun v h : ℕ => gwVirtualDimension F (n+1) β - (∑ t, b t : ℕ) - h - l - v
    (∀ k, 0 < k → ∀ j t x, Y j t (N k x) = N k (Y j t x)) ∧
    (∀ u v i h, Y i h (NP N y u v) ∈ Homog F (n+1) β (d v h)) ∧
    ∀ u v i h t a, qrrFlowEvaluationPairing F (n+1) β
      (Fin.cons (α := fun _ => CohomologyRing F) t a) (d v h) (Y i h (NP N y u v)) =
        qrrFlowGRRBranchValue F hW V _ β b (Fin.cons (α := fun _ => CohomologyRing F)
          (bundleChernCharacter F (V α) l * (((twistExponent F V)^u).coeff v * t)) a) i h := by
  intro N Y y d
  have hc : ∀ k, 0 < k → ∀ j t x, Y j t (N k x) = N k (Y j t x) := by
    intro k _ j t x
    simp only [N, qrrFlowGRRNodeWeight, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    unfold qrrFlowGRRNodeCap
    exact (qrrFlowGRRTwistCharacter F (n+1) β hW V j t _ _ _ k x).symm
  refine ⟨hc,qrrFlowGRRNodeHomogeneous F hW V n β b l E g hr,?_⟩
  intro u v i h t a
  have commute (p q : ℕ) : Y i h (NP N y p q) = NP N (Y i h y) p q := by
    induction p generalizing q with
    | zero => simp only [qrrFlowGRRNodePowers]; split <;> simp
    | succ p ih =>
      rw [qrrFlowGRRNodePowers, qrrFlowGRRNodePowers, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hc k (Finset.mem_Icc.mp hk).1, ih]
  let k := gwVirtualDimension F (n+1) β - (∑ t, b t : ℕ) - h
  let w := ((twistExponent F V)^u).coeff v * t
  have hp := qrrFlowGRRNodePowersTest F hW V n β (k-l) (Y i h y) a u v t
  rw [commute, qrrFlowGRRBranchTest]
  refine hp.trans ?_
  have H := qrrFlowGRREvalTwistedCharacter F (n+1) β hW V i h 0 (V α) l E g hr hV e
    (Fin.cons (α := fun _ => CohomologyRing F) w a) k (BC F (n+1) β b)
  have hupdate : Function.update (Fin.cons (α := fun _ => CohomologyRing F) w a) 0
      (bundleChernCharacter F (V α) l * (Fin.cons (α := fun _ => CohomologyRing F) w a) 0) =
      Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F (V α) l * w) a := by
    funext z
    cases z using Fin.cases <;> simp
  rw [hupdate] at H
  exact H

end HodgeAtoms
