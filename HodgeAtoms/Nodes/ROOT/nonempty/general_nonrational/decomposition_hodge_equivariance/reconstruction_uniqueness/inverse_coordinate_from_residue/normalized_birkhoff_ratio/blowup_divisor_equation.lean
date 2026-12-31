module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.unit_column
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.projected_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.blowup_split_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.project_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.matrix_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.pairing_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.column_parity
import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.low_loop_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor_of_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicTopology.Singular MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped Classical MonObj DirectSum TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
local notation "ℙ" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coefficient step for the divisor equation of the blowup descendant matrix. -/
theorem blowupDivisor_succCoeff
    {K : Type} [Fintype K] [LinearOrder K]
    {NX NY : Type} [AddCommGroup NX] [AddCommGroup NY]
    (DX : AddSubmonoid NX) (e : DX →+ ℝ)
    (hEX_pos : ∀ x : DX, x ≠ 0 → 0 < e x)
    (hEX_fin : ∀ C : ℝ, {x : DX | e x < C}.Finite)
    {H : Type} [Ring H] [Algebra ℂ H]
    (p : K → ZMod 2) (deg : K → ℤ)
    (hpdeg : ∀ a : K, Odd (deg a) ↔ p a = 1)
    (b : Module.Basis K ℂ H)
    (δ : K → ℕ) (χ : NX →+ ℂ) (P : NY →+ NX × ℤ)
    (M Ymat : Matrix K K 𝒮(p,e,ℙ)) (signf : (K →₀ ℕ) → (K →₀ ℕ) → ℤ) (c : H)
    (G : K → NY × (NX × ℤ) → (K →₀ ℕ) → ℤ → H)
    (hGfin : ∀ (d : NX) (m : K →₀ ℕ) (z : ℤ) (i : K),
      ∃ (T : Set NY) (k₀ : ℤ), T.Finite ∧ ∀ (t : NY) (k : ℤ),
        G i (t, (d, k) - P t) m z ≠ 0 → t ∈ T ∧ d ∈ DX ∧ k₀ ≤ k)
    (i j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n' : ℕ)
    (hm : TauCeti.OddSquarefree p m) :
    let coefPow (a : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ) : ℂ :=
      (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    let col : K → (NX × ℤ) → (K →₀ ℕ) → ℤ → H :=
      fun i l m z => ∑ᶠ t : NY, G i (t, l - P t) m z
    let outP : (NX × ℤ) → (K →₀ ℕ) → ℤ → H :=
      fun l m z => χ l.1 • col j l m (z - 1) + c * col j l m z
    (∀ (u m : K →₀ ℕ), signf u m ≠ 0 → u ≤ m) →
    (∀ (u m : K →₀ ℕ), signf u m =
      if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
        bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0) →
    (∀ (j : K) (d : NX) (m : K →₀ ℕ) (k z : ℤ),
      col j (d, k) m z = if hd : d ∈ DX then ∑ i,
        ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (if z ≤ 0 then (PowerSeries.coeff (-z).toNat (((M i j).coeff ⟨d, hd⟩).coeff m)).coeff k else 0)) • b i
        else 0) →
    (∀ (j : K) (d : NX) (hd : d ∈ DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ) (i : K),
      b.repr (col j (d, k) m (-(n : ℤ))) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * coefPow (M i j) ⟨d, hd⟩ m k n) →
    (∀ (j : K) (l : NX × ℤ) (m : K →₀ ℕ) (i : K),
      b.repr (χ l.1 • col j l m (-1) + c * col j l m 0) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (if h : l.1 ∈ DX then coefPow (Ymat i j) ⟨l.1, h⟩ m l.2 0 else 0)) →
    (∀ (u : K →₀ ℕ) (r i : K),
      b.repr (c * b r) i ≠ 0 →
      ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ r)) =
        ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ i))) →
    (∀ (i j : K) (d : DX) (m : K →₀ ℕ),
      ((Ymat i j).coeff d).coeff m =
        PowerSeries.C (PowerSeries.coeff 0 (((Ymat i j).coeff d).coeff m))) →
    (∀ (i r : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (M i r) d m k n ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2)) →
    (∀ (l : NX × ℤ) (m : K →₀ ℕ) (z : ℤ), outP l m z =
      ∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), signf s.2 m •
        (∑ i', b.repr (outP s.1 s.2 0) i' • col i' (l - s.1) (m - s.2) z)) →
    χ d.val * coefPow (M i j) d m k (n' + 1) +
        ∑ r : K, b.repr (c * b r) i * coefPow (M r j) d m k n' =
      coefPow ((M * Ymat) i j) d m k n' := by
  intro coefPow col outP hsign_supp hsign_val hcol_eq hrepr_col hout0 hsign_eq_c hYconst hM_parity hproj'
  let aY : K → NX → (K →₀ ℕ) → ℤ := fun r d' u =>
    if h : d' ∈ DX then
      (PowerSeries.coeff 0 (((Ymat r j).coeff ⟨d', h⟩).coeff u)).order
    else 0
  let bM : K → NX → (K →₀ ℕ) → ℤ := fun r d'' u'' =>
    Classical.choose (Classical.choose_spec (hGfin d'' u'' (-(n' : ℤ)) r))
  have hSfin : ∀ r : K, {s : ((NX × ℤ) × (K →₀ ℕ)) |
      signf s.2 m ≠ 0 ∧ b.repr (outP s.1 s.2 0) r ≠ 0 ∧
        col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ)) ≠ 0}.Finite := by
    intro r
    refine laurent_projected_pairs_finite DX e hEX_pos hEX_fin (l := (d.val, k)) (m := m)
      (aY r) (bM r) _ ?_
    intro s hs
    obtain ⟨hsign, houtne, hcolne⟩ := hs
    rcases s with ⟨⟨d', k'⟩, u⟩
    have hum : u ≤ m := hsign_supp u m hsign
    have houtne0 : b.repr (χ d' • col j (d', k') u (-1) +
        c * col j (d', k') u 0) r ≠ 0 := by
      have h := houtne
      dsimp only [outP] at h
      change b.repr (χ d' • col j (d', k') u (0 - 1) +
        c * col j (d', k') u 0) r ≠ 0 at h
      rw [show (0 : ℤ) - 1 = -1 from by norm_num] at h
      exact h
    have houtne' : ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ r) *
        (if h : d' ∈ DX then coefPow (Ymat r j) ⟨d', h⟩ u k' 0 else 0)) ≠ 0 := by
      rw [← hout0 j (d', k') u r]
      exact houtne0
    have hd'DX : d' ∈ DX := by
      by_contra hdnot
      rw [dif_neg hdnot, mul_zero] at houtne'
      exact houtne' rfl
    have hcoefY : coefPow (Ymat r j) ⟨d', hd'DX⟩ u k' 0 ≠ 0 := by
      rw [dif_pos hd'DX] at houtne'
      intro h0
      exact houtne' (by rw [h0, mul_zero])
    have haY : aY r d' u ≤ k' := by
      dsimp only [aY]
      rw [dif_pos hd'DX]
      exact HahnSeries.order_le_of_coeff_ne_zero hcoefY
    have hcolne' : col r (d.val - d', k - k') (m - u) (-(n' : ℤ)) ≠ 0 := by
      simpa only [Prod.mk_sub_mk] using hcolne
    have hdiff : d.val - d' ∈ DX := by
      by_contra hdnot
      apply hcolne'
      rw [hcol_eq r (d.val - d') (m - u) (k - k') (-(n' : ℤ)), dif_neg hdnot]
    have hcol_bound : bM r (d.val - d') (m - u) ≤ k - k' := by
      by_contra hnot
      apply hcolne'
      change (∑ᶠ t : NY, G r (t, ((d.val - d'), (k - k')) - P t) (m - u) (-(n' : ℤ))) = 0
      refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      by_contra ht
      have hspec := Classical.choose_spec (Classical.choose_spec
        (hGfin (d.val - d') (m - u) (-(n' : ℤ)) r))
      exact hnot (hspec.2 t (k - k') ht).2.2
    exact ⟨hd'DX, hdiff, hum, haY, hcol_bound⟩
  have hfinG : Function.HasFiniteSupport (fun s : ((NX × ℤ) × (K →₀ ℕ)) =>
      signf s.2 m • (∑ r : K, b.repr (outP s.1 s.2 0) r •
        col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ)))) := by
    classical
    have hU : (⋃ r : K, {s : ((NX × ℤ) × (K →₀ ℕ)) |
        signf s.2 m ≠ 0 ∧ b.repr (outP s.1 s.2 0) r ≠ 0 ∧
          col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ)) ≠ 0}).Finite :=
      Set.finite_iUnion hSfin
    refine hU.subset ?_
    intro s hs
    change signf s.2 m • (∑ r : K, b.repr (outP s.1 s.2 0) r •
      col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) ≠ 0 at hs
    rw [Set.mem_iUnion]
    by_cases hsg : signf s.2 m = 0
    · exact absurd (by rw [hsg, zero_smul]) hs
    have hsumne : (∑ r : K, b.repr (outP s.1 s.2 0) r •
        col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) ≠ 0 := by
      intro h0
      exact hs (by rw [h0, smul_zero])
    by_contra hno
    push_neg at hno
    have hzero : ∀ r : K, b.repr (outP s.1 s.2 0) r •
        col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ)) = 0 := by
      intro r
      by_cases h1 : b.repr (outP s.1 s.2 0) r = 0
      · rw [h1, zero_smul]
      by_cases h2 : col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ)) = 0
      · rw [h2, smul_zero]
      · exfalso
        exact (hno r) ⟨hsg, h1, h2⟩
    exact hsumne (Finset.sum_eq_zero fun r _ => hzero r)
  have hproj_eval : b.repr (outP (d.val, k) m (-(n' : ℤ))) i =
      ∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), signf s.2 m •
        (∑ r : K, b.repr (outP s.1 s.2 0) r *
          b.repr (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i) := by
    let evI : H →+ ℂ := AddMonoidHom.mk' (fun x : H => b.repr x i) (by
      intro x y; simp)
    have hevI_smul : ∀ (v : ℂ) (x : H), evI (v • x) = v * evI x := by
      intro v x
      change b.repr (v • x) i = v * b.repr x i
      rw [map_smul]
      simp [evI]
    have hterm : ∀ s : ((NX × ℤ) × (K →₀ ℕ)),
        evI (signf s.2 m • (∑ r : K, b.repr (outP s.1 s.2 0) r •
          col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ)))) =
        signf s.2 m • (∑ r : K, b.repr (outP s.1 s.2 0) r *
          b.repr (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i) := by
      intro s
      rw [← Int.cast_smul_eq_zsmul ℂ (signf s.2 m)
        (∑ r : K, b.repr (outP s.1 s.2 0) r •
          col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ)))]
      rw [hevI_smul]
      rw [show signf s.2 m • (∑ r : K, b.repr (outP s.1 s.2 0) r *
          b.repr (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i) =
        (signf s.2 m : ℂ) * (∑ r : K, b.repr (outP s.1 s.2 0) r *
          b.repr (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i) from
        zsmul_eq_mul _ (signf s.2 m)]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hevI_smul]
      change b.repr (outP s.1 s.2 0) r * b.repr
          (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i =
        b.repr (outP s.1 s.2 0) r * b.repr
          (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i
      rfl
    have hmap := map_finsum evI hfinG
    have hEq := congrArg evI (hproj' (d.val, k) m (-(n' : ℤ)))
    rw [hmap] at hEq
    have hfin : (∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)),
          evI (signf s.2 m • (∑ r : K, b.repr (outP s.1 s.2 0) r •
            col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))))) =
        ∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), signf s.2 m •
          (∑ r : K, b.repr (outP s.1 s.2 0) r *
            b.repr (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i) :=
      finsum_congr fun s => hterm s
    rw [hfin] at hEq
    change b.repr (outP (d.val, k) m (-(n' : ℤ))) i = _
    exact hEq
  have hrw_term : ∀ s : ((NX × ℤ) × (K →₀ ℕ)),
      signf s.2 m • (∑ r : K, b.repr (outP s.1 s.2 0) r *
          b.repr (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i) =
      (signf s.2 m : ℂ) * ∑ r : K,
        (((-1 : ℂ) ^ (TauCeti.oddDegree p s.2 * δ r)) *
          (if h : s.1.1 ∈ DX then coefPow (Ymat r j) ⟨s.1.1, h⟩ s.2 s.1.2 0 else 0)) *
        (((-1 : ℂ) ^ (TauCeti.oddDegree p (m - s.2) * δ i)) *
          (if h : (d.val - s.1.1) ∈ DX then
            coefPow (M i r) ⟨d.val - s.1.1, h⟩ (m - s.2) (k - s.1.2) n' else 0)) := by
    intro s
    rw [zsmul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hout_rw : b.repr (outP s.1 s.2 0) r =
        (-1 : ℂ) ^ (TauCeti.oddDegree p s.2 * δ r) *
          (if h : s.1.1 ∈ DX then coefPow (Ymat r j) ⟨s.1.1, h⟩ s.2 s.1.2 0 else 0) := by
      dsimp only [outP]
      rw [show (0 : ℤ) - 1 = -1 from by norm_num]
      exact hout0 j s.1 s.2 r
    have hcol_rw : b.repr (col r ((d.val, k) - s.1) (m - s.2) (-(n' : ℤ))) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p (m - s.2) * δ i) *
          (if h : (d.val - s.1.1) ∈ DX then
            coefPow (M i r) ⟨d.val - s.1.1, h⟩ (m - s.2) (k - s.1.2) n' else 0) := by
      rw [show (d.val, k) - s.1 = ((d.val - s.1.1), (k - s.1.2)) from rfl]
      by_cases h : (d.val - s.1.1) ∈ DX
      · rw [dif_pos h]
        exact hrepr_col r (d.val - s.1.1) h (m - s.2) (k - s.1.2) n' i
      · rw [dif_neg h]
        have hzero : col r ((d.val - s.1.1), (k - s.1.2)) (m - s.2) (-(n' : ℤ)) = 0 := by
          rw [hcol_eq r (d.val - s.1.1) (m - s.2) (k - s.1.2) (-(n' : ℤ)), dif_neg h]
        rw [hzero, mul_zero]
        rw [show b.repr (0 : H) = (0 : K →₀ ℂ) from map_zero b.repr]
        rfl
    rw [hout_rw, hcol_rw]
  have hproj_eval' : b.repr (outP (d.val, k) m (-(n' : ℤ))) i =
      ∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), (signf s.2 m : ℂ) * ∑ r : K,
        (((-1 : ℂ) ^ (TauCeti.oddDegree p s.2 * δ r)) *
          (if h : s.1.1 ∈ DX then coefPow (Ymat r j) ⟨s.1.1, h⟩ s.2 s.1.2 0 else 0)) *
        (((-1 : ℂ) ^ (TauCeti.oddDegree p (m - s.2) * δ i)) *
          (if h : (d.val - s.1.1) ∈ DX then
            coefPow (M i r) ⟨d.val - s.1.1, h⟩ (m - s.2) (k - s.1.2) n' else 0)) := by
    rw [hproj_eval]
    refine finsum_congr fun s => ?_
    rw [hrw_term s]
  have hpar : ∀ r (l : NX × ℤ) u,
      (if h : l.1 ∈ DX then
        (PowerSeries.coeff n' (((M i r).coeff ⟨l.1, h⟩).coeff u)).coeff l.2 else 0) ≠ 0 →
      (TauCeti.oddDegree p u : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2) := by
    intro r l u h
    by_cases hl : l.1 ∈ DX
    · rw [dif_pos hl] at h
      exact hM_parity i r ⟨l.1, hl⟩ u l.2 n' h
    · rw [dif_neg hl] at h
      exact absurd rfl h
  have hmat := rpow_matrix_convolution (J := K) (L := NX) p DX e deg hpdeg δ M Ymat
    hYconst i j d m k n' hm (1 : ℂ) hpar
  have hmat_lhs_eq : (∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), (signf s.2 m : ℂ) * ∑ r : K,
        (((-1 : ℂ) ^ (TauCeti.oddDegree p s.2 * δ r)) *
          (if h : s.1.1 ∈ DX then coefPow (Ymat r j) ⟨s.1.1, h⟩ s.2 s.1.2 0 else 0)) *
        (((-1 : ℂ) ^ (TauCeti.oddDegree p (m - s.2) * δ i)) *
          (if h : (d.val - s.1.1) ∈ DX then
            coefPow (M i r) ⟨d.val - s.1.1, h⟩ (m - s.2) (k - s.1.2) n' else 0))) =
      (1 : ℂ) * ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        coefPow ((M * Ymat) i j) d m k n') := by
    simpa only [hsign_val, one_mul, coefPow, dif_pos d.property, Prod.fst_sub, Prod.snd_sub,
      Subtype.coe_eta] using hmat
  have hLHS_eval : b.repr (outP (d.val, k) m (-(n' : ℤ))) i =
      (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        coefPow ((M * Ymat) i j) d m k n' := by
    rw [hproj_eval', hmat_lhs_eq, one_mul]
  have hcolv : col j (d.val, k) m (-(n' : ℤ)) =
      ∑ r : K, (((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) *
        coefPow (M r j) d m k n') • b r) := by
    rw [hcol_eq j d.val m k (-(n' : ℤ)), dif_pos d.property]
    have hle : (-(n' : ℤ)) ≤ 0 := by simp
    have hto : (-(-(n' : ℤ))).toNat = n' := by simp
    have hsub : (⟨d.val, d.property⟩ : DX) = d := Subtype.ext rfl
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos hle, hto, hsub]
  have hrepr_c_col : b.repr (c * col j (d.val, k) m (-(n' : ℤ))) i =
      (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        ∑ r : K, b.repr (c * b r) i * coefPow (M r j) d m k n' := by
    rw [hcolv, Finset.mul_sum]
    have hterm : ∀ r : K,
        c * ((((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) *
          coefPow (M r j) d m k n') • b r)) =
        (((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) *
          coefPow (M r j) d m k n') • (c * b r)) := by
      intro r
      let a : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) *
        coefPow (M r j) d m k n'
      change c * (a • b r) = a • (c * b r)
      rw [Algebra.smul_def, Algebra.smul_def]
      calc c * (algebraMap ℂ H a * b r) = c * algebraMap ℂ H a * b r := by rw [mul_assoc]
        _ = algebraMap ℂ H a * c * b r := by rw [Algebra.commutes a c]
        _ = algebraMap ℂ H a * (c * b r) := by rw [mul_assoc]
    simp_rw [hterm]
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm2 : ∀ r : K,
        b.repr ((((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) *
          coefPow (M r j) d m k n') • (c * b r))) i =
        ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) *
          coefPow (M r j) d m k n') * b.repr (c * b r) i := by
      intro r
      rw [map_smul]
      simp
    simp_rw [hterm2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hbr : b.repr (c * b r) i = 0
    · rw [hbr]
      ring
    · rw [hsign_eq_c m r i hbr]
      ring
  have houtP_left : b.repr (outP (d.val, k) m (-(n' : ℤ))) i =
      (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        (χ d.val * coefPow (M i j) d m k (n' + 1) +
          ∑ r : K, b.repr (c * b r) i * coefPow (M r j) d m k n') := by
    have hz1 : -(n' : ℤ) - 1 = -(((n' + 1 : ℕ)) : ℤ) := by push_cast; ring
    dsimp only [outP]
    rw [hz1]
    have hleft : b.repr (χ d.val • col j (d.val, k) m (-(((n' + 1 : ℕ)) : ℤ)) +
        c * col j (d.val, k) m (-(n' : ℤ))) i =
        χ d.val * b.repr (col j (d.val, k) m (-(((n' + 1 : ℕ)) : ℤ))) i +
        b.repr (c * col j (d.val, k) m (-(n' : ℤ))) i := by
      rw [map_add, map_smul]
      simp
    rw [hleft, hrepr_col j d.val d.property m k (n' + 1) i, hrepr_c_col]
    ring
  have hsign_ne : ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hsign_ne (houtP_left.symm.trans hLHS_eval)

/-- The divisor equation of the blowup descendant matrix along a centered even family, for a
degree two class `ξ` of the base and the additive function `χ` of the curve classes that it
defines: the derivative in the Novikov direction `χ`, with the cup product by the pullback of `ξ`
as reference term, is `z⁻¹` times the product with cup product plus the derivative of the
two-point potential. -/
@[blueprint "blowup_descendant_divisor_equation"]
theorem blowupDescendant_divisorEquation
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hc : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {K : Type} [Fintype K] [LinearOrder K] (deg : K → ℤ) (p : K → ZMod 2)
    (e : effectiveNumericalCurveClasses X.structureMap →+ ℝ)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr hc).over) ℂ))
    (F : K → 𝒮(p,e,LaurentSeries ℂ)) (hF : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (hdeg : ∀ i, (deg i : ZMod 2) = p i)
    (hb : ∀ i, ∃ (q : ℕ) (x : _), b i = DirectSum.of _ q x ∧ (q : ZMod 2) = p i)
    (hparity : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (he : e = (ampleCurveEnergy X.structureMap ampleX).comp
      (effectiveNumericalCurveClasses X.structureMap).subtype)
    (M potential : Matrix K K 𝒮(p,e,ℙ)) :
    let Y := smoothCenterBlowupVariety X I r hr hc
    let ex := masterFourierNovikovExponents X I r hr hc g
    let s : ℤ := (if Even r then 1 else 2) * ((r : ℤ) - 1)
    IsDescendantPowerSeriesEvaluation Y b deg p (effectiveNumericalCurveClasses X.structureMap)
      e (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1) F M →
    let coefPow (a : 𝒮(p,e,ℙ)) d m k (n : ℕ) := (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    (∀ i j d m k n, coefPow (potential i j) d m k n = if n = 0 then coefPow (M i j) d m k 1 else 0) →
    let constR (c : ℙ) : 𝒮(p,e,ℙ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _ c)
    let zinv : 𝒮(p,e,ℙ) := constR PowerSeries.X
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    let φ : Y.over ⟶ X.over := Over.homMk I.blowUpπ rfl
    ∀ (ξ : (TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (χ : (oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) →+ ℂ),
      (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
      let c := ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (DirectSum.of _ 2 ξ)
      let cup : Matrix K K 𝒮(p,e,ℙ) := Matrix.of fun i j =>
        constR (PowerSeries.C (HahnSeries.C (b.repr (c * b j) i)))
      let logD (x : 𝒮(p,e,ℙ)) : 𝒮(p,e,ℙ) :=
        ⟨fun d => TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
          (PowerSeries.C (HahnSeries.C (χ d.val))) * x.coeff d,
          fun t => (x.finite_lt t).subset fun d hd =>
            ⟨fun hz => hd.1 (by rw [hz, mul_zero]), hd.2⟩⟩
      M.map logD + (cup * M).map (fun x => zinv * x) =
        (M * (cup + potential.map logD)).map (fun x => zinv * x) := by
  classical
  intro Y ex s hEval coefPow hpot constR zinv
  intro chow rationalize cl mk φ ξ χ hχ c cup logD
  -- Restate the instance block of the statement.
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
  letI : IsProjective X.over.hom := X.projective
  letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.structureMap)
  letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
  letI : T2Space (ComplexPoint X.over) := inferInstance
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom := inferInstance
  letI : AlgebraicGeometry.IsIntegral Y.over.left := Y.isIntegral
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : IsProjective Y.over.hom := Y.projective
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  letI : T2Space (ComplexPoint Y.over) := inferInstance
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
  have hProperBlow : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  haveI : IsProper I.blowUpπ := hProperBlow
  haveI : IsProper (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  haveI : IsProper Y.structureMap := inferInstanceAs (IsProper Y.over.hom)
  haveI hYproperOver : IsProper (Y.over.left ↘ Spec (CommRingCat.of ℂ)) := by
    change IsProper Y.structureMap
    infer_instance
  haveI hYsmoothOver : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (CommRingCat.of ℂ)) := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap
    infer_instance
  haveI hXsmoothOver : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (CommRingCat.of ℂ)) := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap
    infer_instance
  haveI : IsProper φ.left := hProperBlow
  by_cases hKne : Nonempty K
  swap
  · exact Matrix.ext fun i j => (hKne ⟨i⟩).elim
  haveI : Nonempty K := hKne
  obtain ⟨δ, P, A, G, hδ, hP2, hA3, hA4, hA5, hGsol, hGfin, hGcols⟩ :=
    blowupDescendant_splitColumns X I r hr hc g deg p e b F hF hdeg hb hparity ampleX he M hEval
  let DX := effectiveNumericalCurveClasses X.structureMap
  let DY := effectiveNumericalCurveClasses Y.structureMap
  let NY := oneCycleGroup Y.scheme ⧸
    (⨅ L : InvertibleSheaf Y.scheme, (oneCyclePairing Y.structureMap L).ker)
  let NX := oneCycleGroup X.scheme ⧸
    (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let expY : DY → NY × (NX × ℤ) := fun β => (β.val, (0 : NX × ℤ))
  let τbase (l : NX × ℤ) (m : K →₀ ℕ) : H :=
    if h : l.1 ∈ DX then ∑ a, ((((F a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
  let τ (l : NY × (NX × ℤ)) (m : K →₀ ℕ) : H :=
    if l.1 = 0 then τbase l.2 m else 0
  let col : K → (NX × ℤ) → (K →₀ ℕ) → ℤ → H :=
    fun i l m z => ∑ᶠ t : NY, G i (t, l - P t) m z
  let Ymat : Matrix K K 𝒮(p,e,ℙ) := cup + potential.map logD
  have hGsol' : ∀ i : K, OrdinaryFourierSolutionValue Y deg expY (fun _ => (1 : ℂ)) τ
      (fun l m => @ite (Polynomial H) (l = 0 ∧ m = 0)
        (@instDecidableAnd (l = 0) (m = 0) (Classical.propDecidable (l = 0))
          (Finsupp.instDecidableEq m 0))
        (Polynomial.C (b i)) 0) (G i) := by
    intro i
    have h := hGsol i
    have hv : (fun (l : NY × (NX × ℤ)) (m : K →₀ ℕ) =>
          @ite (Polynomial H) (l = 0 ∧ m = 0)
            (@instDecidableAnd (l = 0) (m = 0) (instDecidableEqProd l 0)
              (Finsupp.instDecidableEq m 0))
            (Polynomial.C (b i)) 0)
        = (fun (l : NY × (NX × ℤ)) (m : K →₀ ℕ) =>
          @ite (Polynomial H) (l = 0 ∧ m = 0)
            (@instDecidableAnd (l = 0) (m = 0) (Classical.propDecidable (l = 0))
              (Finsupp.instDecidableEq m 0))
            (Polynomial.C (b i)) 0) := by
      funext l m
      by_cases hh : l = 0 ∧ m = 0 <;> simp [hh]
    rw [hv] at h
    simpa only [expY, τ, τbase, DX] using h
  have hcol_eq : ∀ (j : K) (d : NX) (m : K →₀ ℕ) (k z : ℤ),
      col j (d, k) m z = if hd : d ∈ DX then ∑ i,
        ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (if z ≤ 0 then (PowerSeries.coeff (-z).toNat (((M i j).coeff ⟨d, hd⟩).coeff m)).coeff k else 0)) • b i
        else 0 := by
    intro j d m k z
    exact hGcols j d m k z
  have hrepr_sum_basis : ∀ (s : Finset K) (f : K → ℂ) (i : K),
      b.repr (∑ r ∈ s, f r • b r) i = if i ∈ s then f i else 0 := by
    intro s f i
    rw [map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
  have hG_loop0 : ∀ (i : K) (x : NY × (NX × ℤ)) (m : K →₀ ℕ),
      G i x m 0 = if x = 0 ∧ m = 0 then b i else 0 := by
    intro i x m
    have h := ordinaryFourierSolutionValue_loop_zero (Y := Y) (L := NY × (NX × ℤ)) (J := K)
      deg expY (by simp [expY]) (fun _ => (1 : ℂ)) (by simp) τ (b i) (G i) (hGsol' i) x m
    rw [h]
    by_cases hh : x = 0 ∧ m = 0 <;> simp [hh]
  have hcol0 : ∀ (j : K) (d : NX) (m : K →₀ ℕ) (k : ℤ),
      col j (d, k) m 0 = if d = 0 ∧ m = 0 ∧ k = 0 then b j else 0 := by
    intro j d m k
    dsimp only [col]
    by_cases hdmk : d = 0 ∧ m = 0 ∧ k = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hdmk
      rw [show (∑ᶠ t : NY, G j (t, ((0 : NX), (0 : ℤ)) - P t) (0 : K →₀ ℕ) 0)
            = G j (0, ((0 : NX), (0 : ℤ)) - P 0) 0 0 from by
          refine finsum_eq_single (fun t : NY => G j (t, ((0 : NX), (0 : ℤ)) - P t) 0 0) 0 ?_
          intro t ht
          rw [hG_loop0 j (t, ((0 : NX), (0 : ℤ)) - P t) 0]
          rw [if_neg]
          rintro ⟨hx, -⟩
          exact ht (congrArg Prod.fst hx)]
      simp [hG_loop0]
    · rw [if_neg hdmk]
      refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
      rw [hG_loop0]
      rw [if_neg]
      rintro ⟨hx, hm⟩
      have ht : t = 0 := congrArg Prod.fst hx
      have hlk : (d, k) - P t = (0, 0) := congrArg Prod.snd hx
      rw [ht, map_zero, sub_zero] at hlk
      have hd0 : d = 0 := congrArg Prod.fst hlk
      have hk0 : k = 0 := congrArg Prod.snd hlk
      exact hdmk ⟨hd0, hm, hk0⟩
  have hint_odd_zmod : ∀ x : ℤ, Odd x ↔ (x : ZMod 2) = 1 := by
    intro x
    rw [Int.odd_iff]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hdiv : (x : ZMod 2) = ((x % 2 : ℤ) : ZMod 2) := by
      have hq : x = 2 * (x / 2) + x % 2 := by omega
      conv_lhs => rw [hq]
      push_cast
      rw [h2, zero_mul, zero_add]
    rw [hdiv]
    rcases Int.emod_two_eq_zero_or_one x with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hnat_odd_zmod : ∀ n : ℕ, Odd n ↔ (n : ZMod 2) = 1 := by
    intro n
    rw [← Int.odd_natCast, hint_odd_zmod]
    simp
  have hsum_mod : ∀ m : K →₀ ℕ,
      (((m.sum fun j k => (k : ℤ) * deg j) : ℤ) : ZMod 2) = (TauCeti.oddDegree p m : ZMod 2) := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m₁ m₂ h₁ h₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
          map_add, Int.cast_add, Nat.cast_add, h₁, h₂]
    | single j k =>
        rw [Finsupp.sum_single_index (by simp), TauCeti.oddDegree_single]
        push_cast
        rw [hdeg j]
        have hpj : p j = 0 ∨ p j = 1 := by
          generalize p j = t
          decide +revert
        rcases hpj with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
  have hτpar : ∀ (l : NY × (NX × ℤ)) (m : K →₀ ℕ) (n : ℕ),
      (τ l m) n ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = (n : ZMod 2) := by
    intro l m n hn
    dsimp only [τ] at hn
    by_cases hl : l.1 = 0
    · rw [if_pos hl] at hn
      dsimp only [τbase] at hn
      by_cases hd : l.2.1 ∈ DX
      · rw [dif_pos hd, DirectSum.sum_apply] at hn
        obtain ⟨a, ha⟩ : ∃ a : K,
            (((((F a).coeff ⟨l.2.1, hd⟩).coeff m).coeff l.2.2) • b a) n ≠ 0 := by
          by_contra hall
          push_neg at hall
          exact hn (Finset.sum_eq_zero fun a _ => hall a)
        rw [DirectSum.smul_apply] at ha
        have hba : (b a) n ≠ 0 := fun h0 => ha (by rw [h0, smul_zero])
        have hc : ((((F a).coeff ⟨l.2.1, hd⟩).coeff m).coeff l.2.2) ≠ 0 :=
          fun h0 => ha (by rw [h0, zero_smul])
        have hFne : ((F a).coeff ⟨l.2.1, hd⟩).coeff m ≠ 0 := fun h0 => hc (by rw [h0]; simp)
        have hpar := hparity a ⟨l.2.1, hd⟩ m hFne
        obtain ⟨q, x, hx, hq2⟩ := hb a
        have hnq : n = q := by
          by_contra hne
          apply hba
          rw [hx]
          exact DirectSum.of_eq_of_ne _ _ _ hne
        rw [hpar, hnq]
        exact hq2.symm
      · rw [dif_neg hd, DirectSum.zero_apply] at hn
        exact absurd hn (by simp)
    · rw [if_neg hl] at hn
      exact absurd hn (by simp)
  have hparityτ : ∀ (l : NY × (NX × ℤ)) (m : K →₀ ℕ) (n : ℕ),
      (τ l m) n ≠ 0 → (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j)) := by
    intro l m n hn
    have h1 := hτpar l m n hn
    have h2 := hsum_mod m
    rw [hnat_odd_zmod n, hint_odd_zmod (m.sum fun j k => (k : ℤ) * deg j), ← h1, ← h2]
  have hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0 := by
    intro l m h
    exact hA5 l m h
  have hτ00 : τ 0 0 = 0 := by
    dsimp only [τ, τbase]
    have h01 : ((0 : NY × (NX × ℤ)).1 = 0) := by simp
    rw [if_pos h01]
    have h02 : ((0 : NY × (NX × ℤ)).2.1 ∈ DX) := by simpa [DX] using DX.zero_mem
    rw [dif_pos h02]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h03 : ((0 : NY × (NX × ℤ)).2.2) = 0 := by simp
    have h0d : (⟨((0 : NY × (NX × ℤ)).2.1), h02⟩ : DX) = 0 := by
      apply Subtype.ext
      simp
    have hFa : ((F a).coeff (0 : DX)).coeff (0 : K →₀ ℕ) = 0 := hF a
    have hsc : ((((F a).coeff ⟨((0 : NY × (NX × ℤ)).2.1), h02⟩).coeff (0 : K →₀ ℕ)).coeff
        ((0 : NY × (NX × ℤ)).2.2)) = 0 := by
      rw [h03, h0d, hFa]
      simp
    show ((((F a).coeff ⟨((0 : NY × (NX × ℤ)).2.1), h02⟩).coeff (0 : K →₀ ℕ)).coeff
        ((0 : NY × (NX × ℤ)).2.2)) • b a = 0
    rw [hsc, zero_smul]
  have hcharAdd : ∀ d d' : DY, (fun _ : DY => (1 : ℂ)) (d + d') =
      (fun _ : DY => (1 : ℂ)) d * (fun _ : DY => (1 : ℂ)) d' := by
    intro d d'; simp
  have hexpAdd : ∀ d d' : DY, expY (d + d') = expY d + expY d' := by
    intro d d'
    refine Prod.ext ?_ ?_
    · simp [expY]
    · simp [expY]
  have hexpFibFinite : ∀ x : NY × (NX × ℤ), {d : DY | expY d = x}.Finite := by
    intro x
    refine Set.Subsingleton.finite ?_
    intro d1 h1 d2 h2
    have hv : d1.val = d2.val :=
      congrArg (fun q : NY × (NX × ℤ) => q.1) (h1.trans h2.symm)
    exact Subtype.ext hv
  have hM0 : ∀ (i0 j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ),
      coefPow (M i0 j) d m k 0 =
        if d = 0 ∧ m = 0 ∧ k = 0 then (if i0 = j then (1 : ℂ) else 0) else 0 := by
    intro i0 j d m k
    have hcol := hGcols j d.val m k 0
    rw [dif_pos d.property] at hcol
    have hsimpl : (∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (if (0 : ℤ) ≤ 0 then (PowerSeries.coeff (-(0 : ℤ)).toNat
            (((M i j).coeff ⟨d.val, d.property⟩).coeff m)).coeff k else 0)) • b i)
        = ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (PowerSeries.coeff 0 (((M i j).coeff ⟨d.val, d.property⟩).coeff m)).coeff k) • b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : (0 : ℤ) ≤ 0 := by norm_num
      have hto : (-(0 : ℤ)).toNat = 0 := by simp
      rw [if_pos hle, hto]
    rw [hsimpl] at hcol
    have hL : (∑ᶠ t : NY, G j (t, (d.val, k) - P t) m 0) =
        if d = 0 ∧ m = 0 ∧ k = 0 then b j else 0 := by
      change col j (d.val, k) m 0 = if d = 0 ∧ m = 0 ∧ k = 0 then b j else 0
      rw [hcol0 j d.val m k]
      by_cases hz : d = 0 ∧ m = 0 ∧ k = 0
      · rw [if_pos hz]
        have hdv : d.val = 0 := congrArg Subtype.val hz.1
        rw [if_pos ⟨hdv, hz.2.1, hz.2.2⟩]
      · rw [if_neg hz]
        rw [if_neg]
        rintro ⟨h1, h2, h3⟩
        exact hz ⟨Subtype.ext h1, h2, h3⟩
    rw [hL] at hcol
    have hsub : (⟨d.val, d.property⟩ : DX) = d := Subtype.ext rfl
    rw [hsub] at hcol
    have hLrep : b.repr (if d = 0 ∧ m = 0 ∧ k = 0 then b j else 0) i0 =
        if d = 0 ∧ m = 0 ∧ k = 0 then (if i0 = j then (1 : ℂ) else 0) else 0 := by
      by_cases hz : d = 0 ∧ m = 0 ∧ k = 0
      · rw [if_pos hz, if_pos hz]
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hij : i0 = j
        · rw [if_pos hij, if_pos hij.symm]
        · rw [if_neg hij, if_neg (fun h => hij h.symm)]
      · rw [if_neg hz, if_neg hz, map_zero]
        rfl
    have hRrep : b.repr (∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (PowerSeries.coeff 0 (((M i j).coeff d).coeff m)).coeff k) • b i) i0 =
        ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i0)) * coefPow (M i0 j) d m k 0 := by
      rw [show (∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (PowerSeries.coeff 0 (((M i j).coeff d).coeff m)).coeff k) • b i) =
          ∑ i ∈ Finset.univ, (((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            coefPow (M i j) d m k 0)) • b i from rfl]
      rw [hrepr_sum_basis Finset.univ (fun i => (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        coefPow (M i j) d m k 0) i0]
      simp
    have hsig : ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i0)) * coefPow (M i0 j) d m k 0 =
        (if d = 0 ∧ m = 0 ∧ k = 0 then (if i0 = j then (1 : ℂ) else 0) else 0) := by
      have h := congrArg (fun x : H => b.repr x i0) hcol
      rw [hLrep, hRrep] at h
      exact h.symm
    by_cases hz : d = 0 ∧ m = 0 ∧ k = 0
    · rw [if_pos hz]
      have hm0 : m = 0 := hz.2.1
      subst hm0
      have hsign1 : ((-1 : ℂ) ^ (TauCeti.oddDegree p (0 : K →₀ ℕ) * δ i0)) = 1 := by
        rw [show TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 from by simp]
        simp
      rw [if_pos hz, hsign1, one_mul] at hsig
      exact hsig
    · rw [if_neg hz]
      rw [if_neg hz] at hsig
      have hunit : ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i0)) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      rcases mul_eq_zero.mp hsig with h | h
      · exact absurd h hunit
      · exact h
  have hY_coef0 : ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ),
      coefPow (Ymat i j) d m k 0 =
        χ d.val * coefPow (M i j) d m k 1 +
          (if d = 0 ∧ m = 0 ∧ k = 0 then b.repr (c * b j) i else 0) := by
    intro i j d m k
    have hsum : coefPow (Ymat i j) d m k 0 =
        coefPow (cup i j) d m k 0 + coefPow (logD (potential i j)) d m k 0 := by
      dsimp only [coefPow]
      rw [show (Ymat i j).coeff d =
          (cup i j).coeff d + (logD (potential i j)).coeff d from by
        dsimp only [Ymat]
        rw [Matrix.add_apply, Matrix.map_apply, TauCeti.NovikovSeries.coeff_add]]
      rw [TauCeti.SuperMvPowerSeries.coeff_add, map_add, HahnSeries.coeff_add]
    have hcup : coefPow (cup i j) d m k 0 =
        if d = 0 ∧ m = 0 ∧ k = 0 then b.repr (c * b j) i else 0 := by
      dsimp only [coefPow]
      have hcupdef : cup i j = constR (PowerSeries.C (HahnSeries.C (b.repr (c * b j) i))) := rfl
      rw [hcupdef]
      dsimp only [constR]
      by_cases hd : d = 0
      · subst hd
        rw [TauCeti.NovikovSeries.coeff_single_same]
        by_cases hm : m = 0
        · subst hm
          rw [TauCeti.SuperMvPowerSeries.coeff_C]
          rw [if_pos (by trivial)]
          rw [PowerSeries.coeff_C, if_pos rfl]
          rw [HahnSeries.C_apply, HahnSeries.coeff_single]
          by_cases hk : k = 0 <;> simp [hk]
        · rw [TauCeti.SuperMvPowerSeries.coeff_C]
          simp [hm]
      · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
        simp [hd]
    have hlog : coefPow (logD (potential i j)) d m k 0 =
        χ d.val * coefPow (M i j) d m k 1 := by
      dsimp only [coefPow]
      change (PowerSeries.coeff 0
        (((TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
          (PowerSeries.C (HahnSeries.C (χ d.val))) * (potential i j).coeff d).coeff m))).coeff k = _
      rw [TauCeti.SuperMvPowerSeries.coeff_C_mul]
      rw [PowerSeries.coeff_C_mul]
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
      change χ d.val * coefPow (potential i j) d m k 0 =
        χ d.val * coefPow (M i j) d m k 1
      rw [hpot i j d m k 0, if_pos rfl]
    rw [hsum, hcup, hlog, add_comm]
  have hYconst : ∀ (i j : K) (d : DX) (m : K →₀ ℕ),
      ((Ymat i j).coeff d).coeff m =
        PowerSeries.C (PowerSeries.coeff 0 (((Ymat i j).coeff d).coeff m)) := by
    intro i j d m
    refine PowerSeries.ext fun n => ?_
    by_cases hn : n = 0
    · subst hn; rw [PowerSeries.coeff_C, if_pos rfl]
    · rw [PowerSeries.coeff_C, if_neg hn]
      have h1 : (Ymat i j).coeff d =
          (cup i j).coeff d + (logD (potential i j)).coeff d := by
        dsimp only [Ymat]
        rw [Matrix.add_apply, Matrix.map_apply, TauCeti.NovikovSeries.coeff_add]
      have hcupn : PowerSeries.coeff n (((cup i j).coeff d).coeff m) = 0 := by
        have hcupdef : cup i j = constR (PowerSeries.C (HahnSeries.C (b.repr (c * b j) i))) := rfl
        rw [hcupdef]
        dsimp only [constR]
        by_cases hd : d = 0
        · subst hd
          rw [TauCeti.NovikovSeries.coeff_single_same]
          by_cases hm : m = 0
          · subst hm
            rw [TauCeti.SuperMvPowerSeries.coeff_C]
            rw [if_pos (by trivial)]
            rw [PowerSeries.coeff_C_of_ne_zero hn]
          · rw [TauCeti.SuperMvPowerSeries.coeff_C]
            simp [hm]
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
          simp
      have hlogn : PowerSeries.coeff n (((logD (potential i j)).coeff d).coeff m) = 0 := by
        change PowerSeries.coeff n
          (((TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
            (PowerSeries.C (HahnSeries.C (χ d.val))) * (potential i j).coeff d).coeff m)) = 0
        rw [TauCeti.SuperMvPowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
        have hzero : PowerSeries.coeff n (((potential i j).coeff d).coeff m) = 0 := by
          refine HahnSeries.ext ?_
          funext k
          change (PowerSeries.coeff n (((potential i j).coeff d).coeff m)).coeff k = 0
          rw [show (PowerSeries.coeff n (((potential i j).coeff d).coeff m)).coeff k =
              coefPow (potential i j) d m k n from rfl, hpot i j d m k n, if_neg hn]
        rw [hzero, mul_zero]
      change PowerSeries.coeff n (((Ymat i j).coeff d).coeff m) = 0
      rw [h1, TauCeti.SuperMvPowerSeries.coeff_add, map_add, hcupn, hlogn, add_zero]
  have hrepr_col : ∀ (j : K) (d : NX) (hd : d ∈ DX) (m : K →₀ ℕ) (k : ℤ)
      (n : ℕ) (i : K),
      b.repr (col j (d, k) m (-(n : ℤ))) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * coefPow (M i j) ⟨d, hd⟩ m k n := by
    intro j d hd m k n i
    rw [hcol_eq j d m k (-(n : ℤ)), dif_pos hd]
    have hle : (-(n : ℤ)) ≤ 0 := by simp
    have htoNat : (-(-(n : ℤ))).toNat = n := by simp
    have heq : (∑ r, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) *
          (if (-(n : ℤ)) ≤ 0 then
            (PowerSeries.coeff (-(-(n : ℤ))).toNat (((M r j).coeff ⟨d, hd⟩).coeff m)).coeff k else 0)) • b r)
        = ∑ r, (((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) *
            coefPow (M r j) ⟨d, hd⟩ m k n) • b r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [if_pos hle, htoNat]
    rw [heq, hrepr_sum_basis Finset.univ
      (fun r => (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) * coefPow (M r j) ⟨d, hd⟩ m k n) i]
    simp
  have hrepr_col_neg : ∀ (j : K) (d : NX) (hd : d ∈ DX) (m : K →₀ ℕ) (k : ℤ) (i : K),
      b.repr (col j (d, k) m (-1)) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * coefPow (M i j) ⟨d, hd⟩ m k 1 := by
    intro j d hd m k i
    have h := hrepr_col j d hd m k 1 i
    simpa using h
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let bFin : Module.Basis (Fin (Fintype.card K)) ℂ H := b.reindex eK
  let degFin : Fin (Fintype.card K) → ℕ := fun a => δ (eK.symm a)
  have hbFin : ∀ a, ∃ x, bFin a = DirectSum.of _ (degFin a) x := by
    intro a
    obtain ⟨x, hx⟩ := hδ (eK.symm a)
    exact ⟨x, by dsimp only [bFin, degFin]; rw [Module.Basis.reindex_apply]; exact hx⟩
  have hM_parity : ∀ (i r : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (M i r) d m k n ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2) := by
    intro i r d m k n hne
    have hrepr_col' : b.repr (col r (d.val, k) m (-(n : ℤ))) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * coefPow (M i r) d m k n := by
      have h := hrepr_col r d.val d.property m k n i
      have hsub : (⟨d.val, d.property⟩ : DX) = d := Subtype.ext rfl
      rw [hsub] at h
      exact h
    have hrepr_ne : b.repr (col r (d.val, k) m (-(n : ℤ))) i ≠ 0 := by
      rw [hrepr_col']
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
    have hreprF : bFin.repr (col r (d.val, k) m (-(n : ℤ))) (eK i) ≠ 0 := by
      have heq : bFin.repr (col r (d.val, k) m (-(n : ℤ))) (eK i) =
          b.repr (col r (d.val, k) m (-(n : ℤ))) i := by
        dsimp only [bFin]
        rw [Module.Basis.repr_reindex_apply]
        simp [eK]
      rw [heq]
      exact hrepr_ne
    have hcomp : col r (d.val, k) m (-(n : ℤ)) (δ i) ≠ 0 := by
      have h := bulkRepr_ne_zero_component_ne_zero Y bFin degFin hbFin
        (col r (d.val, k) m (-(n : ℤ))) (eK i) hreprF
      have hdegEi : degFin (eK i) = δ i := by simp [degFin, eK]
      rw [hdegEi] at h
      exact h
    obtain ⟨T, k₀, hTfin, hTsupp⟩ := hGfin d.val m (-(n : ℤ)) r
    have hsubT : Function.support (fun t : NY => G r (t, (d.val, k) - P t) m (-(n : ℤ))) ⊆
        (↑hTfin.toFinset : Set NY) := by
      intro t ht
      exact (hTfin.mem_toFinset).mpr ((hTsupp t k ht).1)
    have hcomp_sum : (∑ t ∈ hTfin.toFinset,
        (G r (t, (d.val, k) - P t) m (-(n : ℤ))) (δ i)) ≠ 0 := by
      have hsum := finsum_eq_sum_of_support_subset
        (fun t : NY => G r (t, (d.val, k) - P t) m (-(n : ℤ))) hsubT
      have hcompcol : col r (d.val, k) m (-(n : ℤ)) (δ i) =
          ∑ t ∈ hTfin.toFinset,
            (G r (t, (d.val, k) - P t) m (-(n : ℤ))) (δ i) := by
        dsimp only [col]
        rw [hsum, DirectSum.sum_apply]
      rw [← hcompcol]
      exact hcomp
    have hex : ∃ t ∈ hTfin.toFinset,
        (G r (t, (d.val, k) - P t) m (-(n : ℤ))) (δ i) ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hcomp_sum (Finset.sum_eq_zero fun t ht => hall t ht)
    obtain ⟨t, htmem, htne⟩ := hex
    exact ordinaryFourierSolutionValue_column_parity (Y := Y) (θ := deg) (p := p)
      (exponent := expY) (ch := fun _ => (1 : ℂ)) (τ := τ) (hτ := hτpar)
      (b := bFin) (deg := degFin) (hb := hbFin) (x := b r) (j := δ r) (hx := hδ r)
      (out := G r) (ho := hGsol' r) (l := (t, (d.val, k) - P t)) (m := m)
      (z := -(n : ℤ)) (n := δ i) (hne := htne)
  have hout0 : ∀ (j : K) (l : NX × ℤ) (m : K →₀ ℕ) (i : K),
      b.repr (χ l.1 • col j l m (-1) + c * col j l m 0) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (if h : l.1 ∈ DX then coefPow (Ymat i j) ⟨l.1, h⟩ m l.2 0 else 0) := by
    intro j l m i
    rcases l with ⟨d, k⟩
    by_cases hd : d ∈ DX
    · have hleft : b.repr (χ d • col j (d, k) m (-1) + c * col j (d, k) m 0) i =
          χ d * b.repr (col j (d, k) m (-1)) i + b.repr (c * col j (d, k) m 0) i := by
        rw [map_add, map_smul]
        simp
      rw [hleft, hrepr_col_neg j d hd m k i, hcol0 j d m k, dif_pos hd]
      by_cases hz : d = 0 ∧ m = 0 ∧ k = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hz
        have hsub0 : (⟨(0 : NX), hd⟩ : DX) = 0 := Subtype.ext rfl
        have hsign1 : (-1 : ℂ) ^ (TauCeti.oddDegree p (0 : K →₀ ℕ) * δ i) = 1 := by
          rw [show TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 from by simp]
          simp
        rw [if_pos ⟨rfl, rfl, rfl⟩, hsign1]
        rw [hY_coef0 i j ⟨(0 : NX), hd⟩ (0 : K →₀ ℕ) (0 : ℤ)]
        rw [if_pos ⟨hsub0, rfl, rfl⟩]
        simp
      · rw [if_neg hz]
        rw [hY_coef0 i j ⟨d, hd⟩ m k]
        have hzsub : ¬ ((⟨d, hd⟩ : DX) = 0 ∧ m = 0 ∧ k = 0) := by
          rintro ⟨h1, h2, h3⟩
          exact hz ⟨congrArg Subtype.val h1, h2, h3⟩
        rw [if_neg hzsub]
        simp only [mul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero]
        ring
    · have hneg0 : col j (d, k) m (-1) = 0 := by
        rw [hcol_eq j d m k (-1), dif_neg hd]
      have hzero0 : col j (d, k) m 0 = 0 := by
        rw [hcol_eq j d m k 0, dif_neg hd]
      rw [hneg0, hzero0]
      dsimp only
      rw [dif_neg hd]
      simp
  have hP1 : ∀ d : DY, (P d.val).1 =
      properNumericalCurvePushforward I.blowUpπ
        (rfl : I.blowUpπ ≫ X.over.hom = (Over.mk (I.blowUpπ ≫ X.over.hom)).hom) d.val := by
    intro d
    have h1 := congrArg Prod.fst (masterFourierNovikovExponents_blowup_apply X I r hr hc g d)
    rw [hP2 d]
    exact h1
  have hP1φ : ∀ d : DY, (P d.val).1 =
      properNumericalCurvePushforward φ.left (Over.w φ) d.val := by
    intro d
    dsimp only [φ]
    exact hP1 d
  let ξY : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    TopCat.singularCohomologyMap (complexAnalytification.map φ) 2 ξ
  have hc_eq : c = DirectSum.of (fun r : ℕ =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξY := by
    dsimp only [c, ξY]
    exact ordinaryCohomologyPullback_of (Point.continuousMap φ) 2 ξ
  have hpair : ∀ d : DY, χ ((P d.val).1) =
      (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξY d.val := by
    have hH : ∀ q : NY, (∀ d : DY, d.val = q → χ ((P q).1) =
        (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξY q) := by
      intro q
      refine QuotientAddGroup.induction_on q ?_
      intro z d hd
      have hPq : (P (QuotientAddGroup.mk z)).1 =
          properNumericalCurvePushforward φ.left (Over.w φ) (QuotientAddGroup.mk z) := by
        have hval : d.val = QuotientAddGroup.mk z := hd
        calc (P (QuotientAddGroup.mk z)).1 = (P d.val).1 := by rw [hval]
          _ = properNumericalCurvePushforward φ.left (Over.w φ) d.val := hP1φ d
          _ = properNumericalCurvePushforward φ.left (Over.w φ) (QuotientAddGroup.mk z) :=
                congrArg (fun x => properNumericalCurvePushforward φ.left (Over.w φ) x) hval
      rw [hPq]
      let cyc : oneCycleGroup X.over.left :=
        ⟨AlgebraicCycle.map φ.left (fun x : Y.over.left => Order.height x)
            (fun y : X.over.left => Order.height y) z.1,
          properCycleMap_support φ.left (Over.w φ) z⟩
      have hpush : properNumericalCurvePushforward φ.left (Over.w φ) (QuotientAddGroup.mk z) =
          mk cyc := properNumericalCurvePushforward_mk φ.left (Over.w φ) z
      have hpp := numericalPairing_proper_pushforward (Y := Y.over) (X := X.over)
        (TopologicalSpace.dim Y.over.left) (TopologicalSpace.dim X.over.left)
        φ ξ (QuotientAddGroup.mk z)
      have hspecX := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairing
        X.over (TopologicalSpace.dim X.over.left)).2.choose_spec.1 ξ
      rw [hpush]
      change χ (mk cyc) =
        (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξY
          (QuotientAddGroup.mk z)
      calc χ (mk cyc) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl cyc) := hχ cyc
        _ = (Classical.choose (numericalPairing X.over (TopologicalSpace.dim X.over.left)).2) ξ
              (mk cyc) := (hspecX cyc).symm
        _ = (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξY
              (QuotientAddGroup.mk z) := by
            rw [← hpp]
            rw [hpush]
    intro d
    exact hH d.val d rfl
  let etaH : (NY × (NX × ℤ)) →+ ℂ :=
    AddMonoidHom.mk' (fun x => χ ((P x.1).1) + χ x.2.1) (by
      intro a b
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel)
  have hpack : ∀ d : DY, etaH (expY d) =
      (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξY d.val := by
    intro d
    have heta : etaH (expY d) = χ ((P d.val).1) := by
      dsimp only [etaH, expY]
      rw [AddMonoidHom.mk'_apply]
      change χ ((P d.val).1) + χ ((0 : NX × ℤ).1) = χ ((P d.val).1)
      have h0 : ((0 : NX × ℤ).1) = 0 := by simp
      rw [h0, map_zero, add_zero]
    rw [heta]
    exact hpair d
  obtain ⟨B, cor, hIn⟩ := ordinaryFSInputsExist Y
  have hexp0 : expY 0 = 0 := by simp [expY]
  have hchar0 : (fun _ : DY => (1 : ℂ)) 0 = 1 := rfl
  have hDiv : ∀ (t : Fin (Fintype.card K)) (d : DY) (Pm : Fin (Fintype.card K) →₀ ℕ) (n : ℕ),
      ∑ i : Fin (Fintype.card K), bFin.repr c i •
        (((fourierLeftBulkCoefficient (fun k => if decide (degFin k % 2 = 1) then (1 : ℤ) else 0) i Pm : ℤ) : ℂ) •
          genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1)) cor
            (bFin t) (decide (degFin t % 2 = 1)) d (Pm + Finsupp.single i 1) (n + 1)) =
      etaH (expY d) •
          genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1)) cor
            (bFin t) (decide (degFin t % 2 = 1)) d Pm (n + 1) +
        c * genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1)) cor
            (bFin t) (decide (degFin t % 2 = 1)) d Pm n := by
    intro t d Pm n
    have hdiv0 := genusZeroFundamentalSolution_divisor Y bFin degFin hbFin B cor hIn ξY t d Pm n
    rw [hpack d]
    rw [hc_eq]
    simpa using hdiv0
  have hEX := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hEX_pos : ∀ x : DX, x ≠ 0 → 0 < e x := by
    rw [he]; exact hEX.1
  have hEX_fin : ∀ C : ℝ, {x : DX | e x < C}.Finite := by
    rw [he]; exact hEX.2
  have hcoef_zero : ∀ (a : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      ¬ TauCeti.OddSquarefree p m → coefPow a d m k n = 0 := by
    intro a d m k n hm
    dsimp only [coefPow]
    rw [(a.coeff d).coeff_eq_zero_of_not_oddSquarefree hm]
    simp
  have hcoef_add : ∀ (a b : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (a + b) d m k n = coefPow a d m k n + coefPow b d m k n := by
    intro a b d m k n
    dsimp only [coefPow]
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      map_add, HahnSeries.coeff_add]
  have hcoef_zero_series : ∀ (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (0 : 𝒮(p,e,ℙ)) d m k n = 0 := by
    intro d m k n
    dsimp only [coefPow]
    simp
  have hcoef_sum : ∀ (s : Finset K) (f : K → 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ)
      (k : ℤ) (n : ℕ),
      coefPow (∑ r ∈ s, f r) d m k n = ∑ r ∈ s, coefPow (f r) d m k n := by
    intro s f d m k n
    induction s using Finset.induction_on with
    | empty => simp [hcoef_zero_series]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, hcoef_add, ih, Finset.sum_insert ha]
  have hlogD_coeff : ∀ (a : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (logD a) d m k n = χ d.val * coefPow a d m k n := by
    intro a d m k n
    dsimp only [coefPow]
    change (PowerSeries.coeff n
      (((TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ)
        (PowerSeries.C (HahnSeries.C (χ d.val))) * a.coeff d).coeff m))).coeff k = _
    rw [TauCeti.SuperMvPowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  have hzinv_coeff : ∀ (a : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (zinv * a) d m k n = if n = 0 then 0 else coefPow a d m k (n - 1) := by
    intro a d m k n
    dsimp only [coefPow]
    have hzinv_def : zinv = constR PowerSeries.X := rfl
    rw [hzinv_def]
    dsimp only [constR]
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul]
    rw [TauCeti.SuperMvPowerSeries.coeff_C_mul]
    cases n with
    | zero =>
        rw [if_pos rfl, PowerSeries.coeff_zero_X_mul]
        simp
    | succ n' =>
        rw [if_neg (Nat.succ_ne_zero n'), PowerSeries.coeff_succ_X_mul]
        simp [Nat.succ_sub_one]
  have hcup_coeff_single : ∀ (i r j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (cup i r * M r j) d m k n =
        b.repr (c * b r) i * coefPow (M r j) d m k n := by
    intro i r j d m k n
    dsimp only [coefPow]
    have hcupdef : cup i r = constR (PowerSeries.C (HahnSeries.C (b.repr (c * b r) i))) := rfl
    rw [hcupdef]
    dsimp only [constR]
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul]
    rw [TauCeti.SuperMvPowerSeries.coeff_C_mul]
    rw [PowerSeries.coeff_C_mul]
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  have hδ_of_c : ∀ (r i : K), b.repr (c * b r) i ≠ 0 →
      (δ r : ZMod 2) = (δ i : ZMod 2) := by
    intro r i hne
    obtain ⟨x, hx⟩ := hδ r
    have hcb : c * b r = DirectSum.of (fun d : ℕ =>
        ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) (2 + δ r)
        ((TopCat.of (ComplexPoint Y.over)).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
          2 (δ r) (2 + δ r) rfl ξY x) := by
      rw [hc_eq, hx]
      exact ordinaryCohomologyRing_of_mul_of (ComplexPoint Y.over) rfl ξY x
    have hcomp : (c * b r) (δ i) ≠ 0 := by
      have hreprF : bFin.repr (c * b r) (eK i) ≠ 0 := by
        have heq : bFin.repr (c * b r) (eK i) = b.repr (c * b r) i := by
          dsimp only [bFin]
          rw [Module.Basis.repr_reindex_apply]
          simp [eK]
        rw [heq]; exact hne
      have h := bulkRepr_ne_zero_component_ne_zero Y bFin degFin hbFin (c * b r) (eK i) hreprF
      have hdegEi : degFin (eK i) = δ i := by simp [degFin, eK]
      rw [hdegEi] at h
      exact h
    have hδi : δ i = 2 + δ r := by
      by_contra hne'
      apply hcomp
      rw [hcb]
      exact DirectSum.of_eq_of_ne (2 + δ r) (δ i) _ hne'
    rw [hδi]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [Nat.cast_add, h2, zero_add]
  have hsign_eq_c : ∀ (u : K →₀ ℕ) (r i : K),
      b.repr (c * b r) i ≠ 0 →
      ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ r)) =
        ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ i)) := by
    intro u r i hne
    have hmod := hδ_of_c r i hne
    apply neg_one_pow_eq_of_modEq_two
    apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
    push_cast
    rw [hmod]
  refine Matrix.ext fun i j => ?_
  refine TauCeti.NovikovSeries.ext fun d => ?_
  refine TauCeti.SuperMvPowerSeries.ext ?_
  funext m
  refine PowerSeries.ext fun n => ?_
  refine HahnSeries.ext ?_
  funext k
  change coefPow ((M.map logD + (cup * M).map (fun x => zinv * x)) i j) d m k n =
    coefPow (((M * Ymat).map (fun x => zinv * x)) i j) d m k n
  by_cases hm : TauCeti.OddSquarefree p m
  swap
  · rw [hcoef_zero ((M.map logD + (cup * M).map (fun x => zinv * x)) i j) d m k n hm,
        hcoef_zero (((M * Ymat).map (fun x => zinv * x)) i j) d m k n hm]
  have hcupM_coeff : ∀ (d' : DX) (m' : K →₀ ℕ) (k' : ℤ) (n' : ℕ),
      coefPow ((cup * M) i j) d' m' k' n' =
        ∑ r : K, b.repr (c * b r) i * coefPow (M r j) d' m' k' n' := by
    intro d' m' k' n'
    rw [Matrix.mul_apply]
    change coefPow (∑ r : K, cup i r * M r j) d' m' k' n' = _
    rw [hcoef_sum Finset.univ (fun r => cup i r * M r j) d' m' k' n']
    simpa using (Finset.sum_congr rfl fun r _ => hcup_coeff_single i r j d' m' k' n')
  have hLHS_zero : coefPow ((M.map logD + (cup * M).map (fun x => zinv * x)) i j) d m k 0 =
      χ d.val * coefPow (M i j) d m k 0 := by
    rw [show (M.map logD + (cup * M).map (fun x => zinv * x)) i j =
        logD (M i j) + zinv * ((cup * M) i j) from rfl]
    rw [hcoef_add, hlogD_coeff, hzinv_coeff]
    simp
  have hRHS_zero : coefPow (((M * Ymat).map (fun x => zinv * x)) i j) d m k 0 = 0 := by
    rw [show ((M * Ymat).map (fun x => zinv * x)) i j = zinv * ((M * Ymat) i j) from rfl]
    rw [hzinv_coeff]
    simp
  have hLHS_succ : ∀ n' : ℕ,
      coefPow ((M.map logD + (cup * M).map (fun x => zinv * x)) i j) d m k (n' + 1) =
        χ d.val * coefPow (M i j) d m k (n' + 1) +
          ∑ r : K, b.repr (c * b r) i * coefPow (M r j) d m k n' := by
    intro n'
    rw [show (M.map logD + (cup * M).map (fun x => zinv * x)) i j =
        logD (M i j) + zinv * ((cup * M) i j) from rfl]
    rw [hcoef_add, hlogD_coeff, hzinv_coeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hcupM_coeff]
  have hRHS_succ : ∀ n' : ℕ,
      coefPow (((M * Ymat).map (fun x => zinv * x)) i j) d m k (n' + 1) =
        coefPow ((M * Ymat) i j) d m k n' := by
    intro n'
    rw [show ((M * Ymat).map (fun x => zinv * x)) i j = zinv * ((M * Ymat) i j) from rfl]
    rw [hzinv_coeff]
    simp
  cases n with
  | zero =>
      rw [hLHS_zero, hRHS_zero, hM0 i j d m k]
      by_cases hz : d = 0 ∧ m = 0 ∧ k = 0
      · rw [if_pos hz]
        have hd0 : d.val = 0 := congrArg Subtype.val hz.1
        rw [hd0, map_zero]
        simp
      · rw [if_neg hz, mul_zero]
  | succ n' =>
      rw [hLHS_succ n', hRHS_succ n']
      let outP : (NX × ℤ) → (K →₀ ℕ) → ℤ → H :=
        fun l m' z => χ l.1 • col j l m' (z - 1) + c * col j l m' z
      have hconnj := (ordinaryFourierSolutionValue_connection_convolution
        (Y := Y) (L := NY × (NX × ℤ)) (J := K) deg expY (fun _ => (1 : ℂ)) A τ
        hcharAdd hexpAdd hexpFibFinite hA3 hA4 hτsupp hτ00 hparityτ
        (N := Fintype.card K) bFin degFin hbFin B cor hIn hexp0 hchar0
        (K := K) b δ hδ G (fun i => hGsol' i) j).2 etaH c hDiv
      let Afun : (NX × ℤ) → (K →₀ ℕ) → H × H →+ H := fun l _ =>
        AddMonoidHom.mk' (fun q => χ l.1 • q.1 + c * q.2) (by
          intro q1 q2
          simp only [Prod.fst_add, Prod.snd_add, smul_add, mul_add]
          abel)
      let signf : (K →₀ ℕ) → (K →₀ ℕ) → ℤ := fun u m' =>
        letI : Decidable (∀ i, Odd (deg i) → m' i ≤ 1) := Classical.propDecidable _
        if u ≤ m' ∧ ∀ i, Odd (deg i) → m' i ≤ 1 then
          bulkKoszulSign deg (u.toMultiset.sort ++ (m' - u).toMultiset.sort).get else 0
      have hsign_supp : ∀ u m' : K →₀ ℕ, signf u m' ≠ 0 → u ≤ m' := by
        intro u m' h
        dsimp only [signf] at h
        by_cases hc : u ≤ m' ∧ ∀ i', Odd (deg i') → m' i' ≤ 1
        · exact hc.1
        · rw [if_neg hc] at h
          exact absurd rfl h
      have hF_eq : ∀ (x : NY × (NX × ℤ)) (m' : K →₀ ℕ) (z : ℤ),
          Afun (x.2 + P x.1) m' (G j x m' (z - 1), G j x m' z) =
            etaH x • G j x m' (z - 1) + c * G j x m' z := by
        intro x m' z
        change χ ((x.2 + P x.1).1) • G j x m' (z - 1) + c * G j x m' z =
          (χ ((P x.1).1) + χ x.2.1) • G j x m' (z - 1) + c * G j x m' z
        have hfst : (x.2 + P x.1).1 = x.2.1 + (P x.1).1 := rfl
        rw [hfst, map_add, add_comm (χ x.2.1) (χ (P x.1).1)]
      have hF_solve : ∀ (l : NY × (NX × ℤ)) (m' : K →₀ ℕ) (z : ℤ),
          Afun (l.2 + P l.1) m' (G j l (m' + 0) (z - 1), G j l m' z) =
            ∑ᶠ s : ((NY × (NX × ℤ)) × (K →₀ ℕ)), signf s.2 m' •
              (∑ i', b.repr (Afun ((s.1).2 + P (s.1).1) s.2
                (G j s.1 (s.2 + 0) (0 - 1), G j s.1 s.2 0)) i' •
                G i' (l - s.1) (m' - s.2) z) := by
        intro l m' z
        rw [show m' + 0 = m' from add_zero m', hF_eq l m' z]
        have hc := hconnj l m' z
        rw [show (fun l m z => etaH l • G j l m (z - 1) + c * G j l m z) l m' z =
          etaH l • G j l m' (z - 1) + c * G j l m' z from rfl] at hc
        simpa only [signf, hF_eq, add_zero] using hc
      have hproj := projected_connection_convolution (B := NY) (L := NX) (J := K) (K := K) (V := H)
        DX e hEX_pos hEX_fin P b G signf hsign_supp hGfin j 0 Afun hF_solve
      have hproj' : ∀ (l : NX × ℤ) (m' : K →₀ ℕ) (z : ℤ), outP l m' z =
          ∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), signf s.2 m' •
            (∑ i', b.repr (outP s.1 s.2 0) i' • col i' (l - s.1) (m' - s.2) z) := by
        intro l m' z
        have h := hproj l m' z
        simpa only [outP, Afun, AddMonoidHom.mk'_apply, add_zero] using h
      have hpdeg : ∀ a : K, Odd (deg a) ↔ p a = 1 := by
        intro a
        rw [hint_odd_zmod (deg a), hdeg a]
      exact blowupDivisor_succCoeff DX e hEX_pos hEX_fin p deg hpdeg b δ χ P M Ymat signf c G hGfin
        i j d m k n' hm hsign_supp
        (fun u m => by
          dsimp only [signf]
          by_cases h : u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 <;> simp [h])
        hcol_eq hrepr_col hout0 hsign_eq_c hYconst hM_parity hproj' 

end HodgeAtoms

