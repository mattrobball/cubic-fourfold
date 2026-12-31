module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative

import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.projected_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.blowup_split_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.project_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.matrix_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_bulk_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.column_parity
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.low_loop_powers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical MonObj

namespace HodgeAtoms

set_option quotPrecheck false
local notation "ℙ" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coefficient step for the bulk quantum differential equation of the blowup descendant matrix. -/
theorem blowupBulk_succCoeff
    {K : Type} [Fintype K] [LinearOrder K]
    {NX NY : Type} [AddCommGroup NX] [AddCommGroup NY]
    (DX : AddSubmonoid NX) (e : DX →+ ℝ)
    (hEX_pos : ∀ x : DX, x ≠ 0 → 0 < e x)
    (hEX_fin : ∀ C : ℝ, {x : DX | e x < C}.Finite)
    {H : Type} [Ring H] [Algebra ℂ H]
    (p : K → ZMod 2) (deg : K → ℤ)
    (hpdeg : ∀ a : K, Odd (deg a) ↔ p a = 1)
    (b : Module.Basis K ℂ H)
    (δ : K → ℕ) (P : NY →+ NX × ℤ)
    (M Ymat : Matrix K K 𝒮(p,e,ℙ)) (signf : (K →₀ ℕ) → (K →₀ ℕ) → ℤ)
    (G : K → NY × (NX × ℤ) → (K →₀ ℕ) → ℤ → H)
    (hGfin : ∀ (d : NX) (m : K →₀ ℕ) (z : ℤ) (i : K),
      ∃ (T : Set NY) (k₀ : ℤ), T.Finite ∧ ∀ (t : NY) (k : ℤ),
        G i (t, (d, k) - P t) m z ≠ 0 → t ∈ T ∧ d ∈ DX ∧ k₀ ≤ k)
    (a i j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n' : ℕ)
    (hm : TauCeti.OddSquarefree p m)
    (cScalar : ℂ) (hcScalar : cScalar ≠ 0) :
    let coefPow (x : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ) : ℂ :=
      (PowerSeries.coeff n ((x.coeff d).coeff m)).coeff k
    let col : K → (NX × ℤ) → (K →₀ ℕ) → ℤ → H :=
      fun i l m z => ∑ᶠ t : NY, G i (t, l - P t) m z
    let outP : (NX × ℤ) → (K →₀ ℕ) → ℤ → H :=
      fun l m z => (fourierLeftBulkCoefficient deg a m) • col j l (m + Finsupp.single a 1) (z - 1)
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
    (∀ (l : NX × ℤ) (u : K →₀ ℕ) (r : K),
      b.repr (outP l u 0) r =
        cScalar * ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ r) *
          (if h : l.1 ∈ DX then coefPow (Ymat r j) ⟨l.1, h⟩ u l.2 0 else 0))) →
    (b.repr (outP (d.val, k) m (-(n' : ℤ))) i =
      cScalar * ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        (((m a : ℂ) + 1) * (-1 : ℂ) ^ TauCeti.koszulExponent p m (Finsupp.single a 1) *
          coefPow (M i j) d (m + Finsupp.single a 1) k (n' + 1)))) →
    (∀ (i j : K) (d : DX) (m : K →₀ ℕ),
      ((Ymat i j).coeff d).coeff m =
        PowerSeries.C (PowerSeries.coeff 0 (((Ymat i j).coeff d).coeff m))) →
    (∀ (i r : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (M i r) d m k n ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2)) →
    (∀ (l : NX × ℤ) (m : K →₀ ℕ) (z : ℤ), outP l m z =
      ∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), signf s.2 m •
        (∑ i', b.repr (outP s.1 s.2 0) i' • col i' (l - s.1) (m - s.2) z)) →
    ((m a : ℂ) + 1) * (-1 : ℂ) ^ TauCeti.koszulExponent p m (Finsupp.single a 1) *
        coefPow (M i j) d (m + Finsupp.single a 1) k (n' + 1) =
      coefPow ((M * Ymat) i j) d m k n' := by
  intro coefPow col outP hsign_supp hsign_val hcol_eq hrepr_col hout0 houtP_left
    hYconst hM_parity hproj'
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
    have houtne' : cScalar * ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ r) *
        (if h : d' ∈ DX then coefPow (Ymat r j) ⟨d', h⟩ u k' 0 else 0)) ≠ 0 := by
      rw [← hout0 (d', k') u r]
      exact houtne
    have hd'DX : d' ∈ DX := by
      by_contra hdnot
      rw [dif_neg hdnot, mul_zero, mul_zero] at houtne'
      exact houtne' rfl
    have hcoefY : coefPow (Ymat r j) ⟨d', hd'DX⟩ u k' 0 ≠ 0 := by
      rw [dif_pos hd'DX] at houtne'
      intro h0
      exact houtne' (by rw [h0, mul_zero, mul_zero])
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
        (cScalar * (((-1 : ℂ) ^ (TauCeti.oddDegree p s.2 * δ r)) *
          (if h : s.1.1 ∈ DX then coefPow (Ymat r j) ⟨s.1.1, h⟩ s.2 s.1.2 0 else 0))) *
        (((-1 : ℂ) ^ (TauCeti.oddDegree p (m - s.2) * δ i)) *
          (if h : (d.val - s.1.1) ∈ DX then
            coefPow (M i r) ⟨d.val - s.1.1, h⟩ (m - s.2) (k - s.1.2) n' else 0)) := by
    intro s
    rw [zsmul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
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
    rw [hout0 s.1 s.2 r, hcol_rw]
  have hproj_eval' : b.repr (outP (d.val, k) m (-(n' : ℤ))) i =
      ∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), (signf s.2 m : ℂ) * ∑ r : K,
        (cScalar * (((-1 : ℂ) ^ (TauCeti.oddDegree p s.2 * δ r)) *
          (if h : s.1.1 ∈ DX then coefPow (Ymat r j) ⟨s.1.1, h⟩ s.2 s.1.2 0 else 0))) *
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
    hYconst i j d m k n' hm cScalar hpar
  have hmat_lhs_eq : (∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), (signf s.2 m : ℂ) * ∑ r : K,
        (cScalar * (((-1 : ℂ) ^ (TauCeti.oddDegree p s.2 * δ r)) *
          (if h : s.1.1 ∈ DX then coefPow (Ymat r j) ⟨s.1.1, h⟩ s.2 s.1.2 0 else 0))) *
        (((-1 : ℂ) ^ (TauCeti.oddDegree p (m - s.2) * δ i)) *
          (if h : (d.val - s.1.1) ∈ DX then
            coefPow (M i r) ⟨d.val - s.1.1, h⟩ (m - s.2) (k - s.1.2) n' else 0))) =
      cScalar * ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        coefPow ((M * Ymat) i j) d m k n') := by
    simpa only [hsign_val, coefPow, dif_pos d.property, Prod.fst_sub, Prod.snd_sub,
      Subtype.coe_eta] using hmat
  have hLHS_eval : b.repr (outP (d.val, k) m (-(n' : ℤ))) i =
      cScalar * ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        coefPow ((M * Ymat) i j) d m k n') := by
    rw [hproj_eval', hmat_lhs_eq]
  have hsign_ne : ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  exact mul_left_cancel₀ hsign_ne (mul_left_cancel₀ hcScalar (houtP_left.symm.trans hLHS_eval))

/-- The bulk quantum differential equation of the blowup descendant matrix along a centered
even family: the derivative in a bulk variable is `z⁻¹` times the product with the derivative of
the two-point potential. -/
@[blueprint "blowup_descendant_bulk_equation"]
theorem blowupDescendant_bulkEquation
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
    ∀ a : K,
    let bulkD (x : 𝒮(p,e,ℙ)) : 𝒮(p,e,ℙ) :=
      ⟨fun d => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d),
        fun t => (x.finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩
    M.map bulkD = (M * potential.map bulkD).map (fun x => zinv * x) := by
  classical
  intro Y ex s hEval coefPow hpot constR zinv a bulkD
  haveI : IsProper Y.structureMap := inferInstanceAs (IsProper Y.over.hom)
  haveI hYproperOver : IsProper (Y.over.left ↘ Spec (CommRingCat.of ℂ)) := by
    change IsProper Y.structureMap
    infer_instance
  haveI hYsmoothOver : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (CommRingCat.of ℂ)) := by
    change SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap
    infer_instance
  by_cases hKne : Nonempty K
  swap
  · exact Matrix.ext fun i j => (hKne ⟨i⟩).elim
  haveI : Nonempty K := hKne
  obtain ⟨δ, P, A, G, hδ, _hP2, hA3, hA4, hA5, hGsol, hGfin, hGcols⟩ :=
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
    if h : l.1 ∈ DX then ∑ idx, ((((F idx).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b idx else 0
  let τ (l : NY × (NX × ℤ)) (m : K →₀ ℕ) : H :=
    if l.1 = 0 then τbase l.2 m else 0
  let col : K → (NX × ℤ) → (K →₀ ℕ) → ℤ → H :=
    fun i l m z => ∑ᶠ t : NY, G i (t, l - P t) m z
  let Ymat : Matrix K K 𝒮(p,e,ℙ) := potential.map bulkD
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
      b.repr (∑ idx ∈ s, f idx • b idx) i = if i ∈ s then f i else 0 := by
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
      exact hdmk ⟨congrArg Prod.fst hlk, hm, congrArg Prod.snd hlk⟩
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
  have hpdeg : ∀ idx : K, Odd (deg idx) ↔ p idx = 1 := by
    intro idx
    rw [hint_odd_zmod (deg idx), hdeg idx]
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
        obtain ⟨idx, hidx⟩ : ∃ idx : K,
            (((((F idx).coeff ⟨l.2.1, hd⟩).coeff m).coeff l.2.2) • b idx) n ≠ 0 := by
          by_contra hall
          push_neg at hall
          exact hn (Finset.sum_eq_zero fun idx _ => hall idx)
        rw [DirectSum.smul_apply] at hidx
        have hba : (b idx) n ≠ 0 := fun h0 => hidx (by rw [h0, smul_zero])
        have hcc : ((((F idx).coeff ⟨l.2.1, hd⟩).coeff m).coeff l.2.2) ≠ 0 :=
          fun h0 => hidx (by rw [h0, zero_smul])
        have hFne : ((F idx).coeff ⟨l.2.1, hd⟩).coeff m ≠ 0 := fun h0 => hcc (by rw [h0]; simp)
        have hpar := hparity idx ⟨l.2.1, hd⟩ m hFne
        obtain ⟨q, x, hx, hq2⟩ := hb idx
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
  have hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0 := fun l m h => hA5 l m h
  have hτ00 : τ 0 0 = 0 := by
    dsimp only [τ, τbase]
    have h01 : ((0 : NY × (NX × ℤ)).1 = 0) := by simp
    rw [if_pos h01]
    have h02 : ((0 : NY × (NX × ℤ)).2.1 ∈ DX) := by simpa [DX] using DX.zero_mem
    rw [dif_pos h02]
    refine Finset.sum_eq_zero fun idx _ => ?_
    have h03 : ((0 : NY × (NX × ℤ)).2.2) = 0 := by simp
    have h0d : (⟨((0 : NY × (NX × ℤ)).2.1), h02⟩ : DX) = 0 := by
      apply Subtype.ext
      simp
    have hsc : ((((F idx).coeff ⟨((0 : NY × (NX × ℤ)).2.1), h02⟩).coeff (0 : K →₀ ℕ)).coeff
        ((0 : NY × (NX × ℤ)).2.2)) = 0 := by
      rw [h03, h0d, hF idx]
      simp
    show ((((F idx).coeff ⟨((0 : NY × (NX × ℤ)).2.1), h02⟩).coeff (0 : K →₀ ℕ)).coeff
        ((0 : NY × (NX × ℤ)).2.2)) • b idx = 0
    rw [hsc, zero_smul]
  have hcharAdd : ∀ d d' : DY, (fun _ : DY => (1 : ℂ)) (d + d') =
      (fun _ : DY => (1 : ℂ)) d * (fun _ : DY => (1 : ℂ)) d' := fun _ _ => by simp
  have hexpAdd : ∀ d d' : DY, expY (d + d') = expY d + expY d' := fun _ _ =>
    Prod.ext (by simp [expY]) (by simp [expY])
  have hexpFibFinite : ∀ x : NY × (NX × ℤ), {d : DY | expY d = x}.Finite := by
    intro x
    refine Set.Subsingleton.finite ?_
    intro d1 h1 d2 h2
    exact Subtype.ext (congrArg (fun q : NY × (NX × ℤ) => q.1) (h1.trans h2.symm))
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
      rw [if_pos (le_refl (0 : ℤ)), neg_zero, Int.toNat_zero]
    rw [hsimpl] at hcol
    have hL : (∑ᶠ t : NY, G j (t, (d.val, k) - P t) m 0) =
        if d = 0 ∧ m = 0 ∧ k = 0 then b j else 0 := by
      change col j (d.val, k) m 0 = if d = 0 ∧ m = 0 ∧ k = 0 then b j else 0
      rw [hcol0 j d.val m k]
      by_cases hz : d = 0 ∧ m = 0 ∧ k = 0
      · rw [if_pos hz, if_pos ⟨congrArg Subtype.val hz.1, hz.2.1, hz.2.2⟩]
      · rw [if_neg hz, if_neg]
        rintro ⟨h1, h2, h3⟩
        exact hz ⟨Subtype.ext h1, h2, h3⟩
    rw [hL] at hcol
    have hsub : (⟨d.val, d.property⟩ : DX) = d := Subtype.ext rfl
    rw [hsub] at hcol
    have hLrep : b.repr (if d = 0 ∧ m = 0 ∧ k = 0 then b j else 0) i0 =
        if d = 0 ∧ m = 0 ∧ k = 0 then (if i0 = j then (1 : ℂ) else 0) else 0 := by
      by_cases hz : d = 0 ∧ m = 0 ∧ k = 0
      · rw [if_pos hz, if_pos hz, Module.Basis.repr_self, Finsupp.single_apply]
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
      exact (mul_eq_zero.mp hsig).resolve_left hunit
  have hcoef_zero : ∀ (x : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      ¬ TauCeti.OddSquarefree p m → coefPow x d m k n = 0 := by
    intro x d m k n hm
    dsimp only [coefPow]
    rw [(x.coeff d).coeff_eq_zero_of_not_oddSquarefree hm]
    simp
  have hbulkD_coeff : ∀ (x : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (hm : TauCeti.OddSquarefree p m)
      (k : ℤ) (n : ℕ),
      coefPow (bulkD x) d m k n =
        ((m a : ℂ) + 1) * (-1 : ℂ) ^ TauCeti.koszulExponent p m (Finsupp.single a 1) *
          coefPow x d (m + Finsupp.single a 1) k n := by
    intro x d m hm k n
    dsimp only [coefPow]
    change (PowerSeries.coeff n
      ((TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id ℙ ℙ) a (x.coeff d)).coeff m)).coeff k = _
    rw [TauCeti.SuperMvPowerSeries.coeff_pderiv]
    set y : ℙ := (x.coeff d).coeff (m + Finsupp.single a 1)
    set kost : ℕ := TauCeti.koszulExponent p m (Finsupp.single a 1)
    have hsign : ((-1 : ℤˣ) ^ kost • y) = PowerSeries.C ((-1 : LaurentSeries ℂ) ^ kost) * y := by
      simp only [Units.smul_def, Units.val_pow_eq_pow_val, zsmul_eq_mul, Int.cast_pow,
        map_pow, map_neg, map_one]
      push_cast
      ring_nf
    have hstep : ((m a : ℙ) + 1) * ((-1 : ℤˣ) ^ kost • y) =
        ((m a + 1 : ℕ) : ℙ) * (PowerSeries.C ((-1 : LaurentSeries ℂ) ^ kost) * y) := by
      rw [hsign]
      push_cast
      ring
    rw [hstep, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_C_mul]
    have hconst : ((m a + 1 : ℕ) : LaurentSeries ℂ) = HahnSeries.C ((m a : ℂ) + 1) := by
      rw [map_add, map_one, map_natCast, Nat.cast_add_one]
    have hconst2 : (-1 : LaurentSeries ℂ) ^ kost = HahnSeries.C ((-1 : ℂ) ^ kost) := by
      rw [map_pow, map_neg, map_one]
    rw [hconst, hconst2, ← mul_assoc, ← map_mul, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul]
  have hYconst : ∀ (i j : K) (d : DX) (m : K →₀ ℕ),
      ((Ymat i j).coeff d).coeff m =
        PowerSeries.C (PowerSeries.coeff 0 (((Ymat i j).coeff d).coeff m)) := by
    intro i j d m
    refine PowerSeries.ext fun n => ?_
    by_cases hn : n = 0
    · subst hn; rw [PowerSeries.coeff_C, if_pos rfl]
    · rw [PowerSeries.coeff_C, if_neg hn]
      refine HahnSeries.ext ?_
      funext k
      change coefPow (bulkD (potential i j)) d m k n = 0
      by_cases hm : TauCeti.OddSquarefree p m
      · rw [hbulkD_coeff (potential i j) d m hm k n, hpot i j d (m + Finsupp.single a 1) k n,
          if_neg hn, mul_zero]
      · exact hcoef_zero (bulkD (potential i j)) d m k n hm
  have hrepr_col : ∀ (j : K) (d : NX) (hd : d ∈ DX) (m : K →₀ ℕ) (k : ℤ)
      (n : ℕ) (i : K),
      b.repr (col j (d, k) m (-(n : ℤ))) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * coefPow (M i j) ⟨d, hd⟩ m k n := by
    intro j d hd m k n i
    rw [hcol_eq j d m k (-(n : ℤ)), dif_pos hd]
    have hle : (-(n : ℤ)) ≤ 0 := by simp
    have htoNat : (-(-(n : ℤ))).toNat = n := by simp
    have heq : (∑ idx, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ idx) *
          (if (-(n : ℤ)) ≤ 0 then
            (PowerSeries.coeff (-(-(n : ℤ))).toNat (((M idx j).coeff ⟨d, hd⟩).coeff m)).coeff k else 0)) • b idx)
        = ∑ idx, (((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ idx) *
            coefPow (M idx j) ⟨d, hd⟩ m k n) • b idx) := by
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [if_pos hle, htoNat]
    rw [heq, hrepr_sum_basis Finset.univ
      (fun idx => (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ idx) * coefPow (M idx j) ⟨d, hd⟩ m k n) i]
    simp
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let bFin : Module.Basis (Fin (Fintype.card K)) ℂ H := b.reindex eK
  let degFin : Fin (Fintype.card K) → ℕ := fun idx => δ (eK.symm idx)
  have hbFin : ∀ idx, ∃ x, bFin idx = DirectSum.of _ (degFin idx) x := by
    intro idx
    obtain ⟨x, hx⟩ := hδ (eK.symm idx)
    exact ⟨x, by dsimp only [bFin, degFin]; rw [Module.Basis.reindex_apply]; exact hx⟩
  have hM_parity : ∀ (i idx : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (M i idx) d m k n ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = (δ i : ZMod 2) + (δ idx : ZMod 2) := by
    intro i idx d m k n hne
    have hrepr_col' : b.repr (col idx (d.val, k) m (-(n : ℤ))) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * coefPow (M i idx) d m k n := by
      have h := hrepr_col idx d.val d.property m k n i
      have hsub : (⟨d.val, d.property⟩ : DX) = d := Subtype.ext rfl
      rw [hsub] at h
      exact h
    have hrepr_ne : b.repr (col idx (d.val, k) m (-(n : ℤ))) i ≠ 0 := by
      rw [hrepr_col']
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
    have hreprF : bFin.repr (col idx (d.val, k) m (-(n : ℤ))) (eK i) ≠ 0 := by
      have heq : bFin.repr (col idx (d.val, k) m (-(n : ℤ))) (eK i) =
          b.repr (col idx (d.val, k) m (-(n : ℤ))) i := by
        dsimp only [bFin]
        rw [Module.Basis.repr_reindex_apply]
        simp [eK]
      rw [heq]
      exact hrepr_ne
    have hcomp : col idx (d.val, k) m (-(n : ℤ)) (δ i) ≠ 0 := by
      have h := bulkRepr_ne_zero_component_ne_zero Y bFin degFin hbFin
        (col idx (d.val, k) m (-(n : ℤ))) (eK i) hreprF
      have hdegEi : degFin (eK i) = δ i := by simp [degFin, eK]
      rw [hdegEi] at h
      exact h
    obtain ⟨T, k₀, hTfin, hTsupp⟩ := hGfin d.val m (-(n : ℤ)) idx
    have hsubT : Function.support (fun t : NY => G idx (t, (d.val, k) - P t) m (-(n : ℤ))) ⊆
        (↑hTfin.toFinset : Set NY) := by
      intro t ht
      exact (hTfin.mem_toFinset).mpr ((hTsupp t k ht).1)
    have hcomp_sum : (∑ t ∈ hTfin.toFinset,
        (G idx (t, (d.val, k) - P t) m (-(n : ℤ))) (δ i)) ≠ 0 := by
      have hsum := finsum_eq_sum_of_support_subset
        (fun t : NY => G idx (t, (d.val, k) - P t) m (-(n : ℤ))) hsubT
      have hcompcol : col idx (d.val, k) m (-(n : ℤ)) (δ i) =
          ∑ t ∈ hTfin.toFinset,
            (G idx (t, (d.val, k) - P t) m (-(n : ℤ))) (δ i) := by
        dsimp only [col]
        rw [hsum, DirectSum.sum_apply]
      rw [← hcompcol]
      exact hcomp
    have hex : ∃ t ∈ hTfin.toFinset,
        (G idx (t, (d.val, k) - P t) m (-(n : ℤ))) (δ i) ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hcomp_sum (Finset.sum_eq_zero fun t ht => hall t ht)
    obtain ⟨t, _htmem, htne⟩ := hex
    exact ordinaryFourierSolutionValue_column_parity (Y := Y) (θ := deg) (p := p)
      (exponent := expY) (ch := fun _ => (1 : ℂ)) (τ := τ) (hτ := hτpar)
      (b := bFin) (deg := degFin) (hb := hbFin) (x := b idx) (j := δ idx) (hx := hδ idx)
      (out := G idx) (ho := hGsol' idx) (l := (t, (d.val, k) - P t)) (m := m)
      (z := -(n : ℤ)) (n := δ i) (hne := htne)
  obtain ⟨B, cor, hIn⟩ := ordinaryFSInputsExist Y
  have hexp0 : expY 0 = 0 := by simp [expY]
  have hchar0 : (fun _ : DY => (1 : ℂ)) 0 = 1 := rfl
  have hEX := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hEX_pos : ∀ x : DX, x ≠ 0 → 0 < e x := by rw [he]; exact hEX.1
  have hEX_fin : ∀ C : ℝ, {x : DX | e x < C}.Finite := by rw [he]; exact hEX.2
  have hzinv_coeff : ∀ (x : 𝒮(p,e,ℙ)) (d : DX) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (zinv * x) d m k n = if n = 0 then 0 else coefPow x d m k (n - 1) := by
    intro x d m k n
    dsimp only [coefPow]
    have hzinv_def : zinv = constR PowerSeries.X := rfl
    rw [hzinv_def]
    dsimp only [constR]
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul, TauCeti.SuperMvPowerSeries.coeff_C_mul]
    cases n with
    | zero =>
        rw [if_pos rfl, PowerSeries.coeff_zero_X_mul]
        simp
    | succ n' =>
        rw [if_neg (Nat.succ_ne_zero n'), PowerSeries.coeff_succ_X_mul]
        simp [Nat.succ_sub_one]
  refine Matrix.ext fun i j => ?_
  refine TauCeti.NovikovSeries.ext fun d => ?_
  refine TauCeti.SuperMvPowerSeries.ext ?_
  funext m
  refine PowerSeries.ext fun n => ?_
  refine HahnSeries.ext ?_
  funext k
  change coefPow (bulkD (M i j)) d m k n = coefPow (zinv * ((M * Ymat) i j)) d m k n
  by_cases hm : TauCeti.OddSquarefree p m
  swap
  · rw [hcoef_zero (bulkD (M i j)) d m k n hm,
        hcoef_zero (zinv * ((M * Ymat) i j)) d m k n hm]
  rw [hbulkD_coeff (M i j) d m hm k n, hzinv_coeff]
  cases n with
  | zero =>
      rw [if_pos rfl]
      have hmz : m + Finsupp.single a (1 : ℕ) ≠ 0 := by
        intro h
        have hma : (m + Finsupp.single a (1 : ℕ)) a = 0 := by rw [h]; rfl
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at hma
        exact Nat.succ_ne_zero (m a) hma
      rw [hM0 i j d (m + Finsupp.single a 1) k, if_neg (fun h => hmz h.2.1), mul_zero]
  | succ n' =>
      rw [if_neg (Nat.succ_ne_zero n'), Nat.add_sub_cancel]
      let cScalar : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p (Finsupp.single a 1) * (δ j + 1))
      have hcScalar : cScalar ≠ 0 := pow_ne_zero _ (by norm_num)
      let outP : (NX × ℤ) → (K →₀ ℕ) → ℤ → H :=
        fun l u z => (fourierLeftBulkCoefficient deg a u) • col j l (u + Finsupp.single a 1) (z - 1)
      have hbulk_repr : ∀ (idx : K) (d' : NX) (hd' : d' ∈ DX) (u : K →₀ ℕ) (k' : ℤ) (t : ℕ),
          b.repr ((fourierLeftBulkCoefficient deg a u) •
            col j (d', k') (u + Finsupp.single a 1) (-((t + 1 : ℕ) : ℤ))) idx =
          cScalar * ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ idx) *
            (((u a : ℂ) + 1) * (-1 : ℂ) ^ TauCeti.koszulExponent p u (Finsupp.single a 1) *
              coefPow (M idx j) ⟨d', hd'⟩ (u + Finsupp.single a 1) k' (t + 1))) := by
        intro idx d' hd' u k' t
        rw [← Int.cast_smul_eq_zsmul ℂ, map_smul, Finsupp.smul_apply, smul_eq_mul,
          hrepr_col j d' hd' (u + Finsupp.single a 1) k' (t + 1) idx]
        by_cases hMzero : coefPow (M idx j) ⟨d', hd'⟩ (u + Finsupp.single a 1) k' (t + 1) = 0
        · rw [hMzero, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero]
        · have hsf : TauCeti.OddSquarefree p (u + Finsupp.single a 1) := by
            by_contra hnot
            exact hMzero (hcoef_zero (M idx j) ⟨d', hd'⟩ (u + Finsupp.single a 1) k' (t + 1) hnot)
          have hpar := hM_parity idx j ⟨d', hd'⟩ (u + Finsupp.single a 1) k' (t + 1) hMzero
          have hfac := descendant_signed_bulk_factor deg p hpdeg u a (δ idx) (δ j) hsf hpar
          dsimp only [cScalar]
          calc (fourierLeftBulkCoefficient deg a u : ℂ) *
                ((-1 : ℂ) ^ (TauCeti.oddDegree p (u + Finsupp.single a 1) * δ idx) *
                  coefPow (M idx j) ⟨d', hd'⟩ (u + Finsupp.single a 1) k' (t + 1))
              = ((fourierLeftBulkCoefficient deg a u : ℂ) *
                  (-1 : ℂ) ^ (TauCeti.oddDegree p (u + Finsupp.single a 1) * δ idx)) *
                  coefPow (M idx j) ⟨d', hd'⟩ (u + Finsupp.single a 1) k' (t + 1) := by ring
            _ = (((-1 : ℂ) ^ (TauCeti.oddDegree p (Finsupp.single a 1) * (δ j + 1)) *
                  (-1 : ℂ) ^ (TauCeti.oddDegree p u * δ idx) * ((u a : ℂ) + 1) *
                  (-1 : ℂ) ^ TauCeti.koszulExponent p u (Finsupp.single a 1))) *
                  coefPow (M idx j) ⟨d', hd'⟩ (u + Finsupp.single a 1) k' (t + 1) := by rw [hfac]
            _ = _ := by ring
      have hout0 : ∀ (l : NX × ℤ) (u : K →₀ ℕ) (idx : K),
          b.repr (outP l u 0) idx =
            cScalar * ((-1 : ℂ) ^ (TauCeti.oddDegree p u * δ idx) *
              (if h : l.1 ∈ DX then coefPow (Ymat idx j) ⟨l.1, h⟩ u l.2 0 else 0)) := by
        intro l u idx
        rcases l with ⟨d', k'⟩
        by_cases hd' : d' ∈ DX
        · rw [dif_pos hd']
          have h0 : outP (d', k') u 0 =
              (fourierLeftBulkCoefficient deg a u) •
                col j (d', k') (u + Finsupp.single a 1) (-((0 + 1 : ℕ) : ℤ)) := by
            dsimp only [outP]
            norm_num
          rw [h0, hbulk_repr idx d' hd' u k' 0]
          by_cases hu : TauCeti.OddSquarefree p u
          · rw [show Ymat idx j = bulkD (potential idx j) from rfl,
              hbulkD_coeff (potential idx j) ⟨d', hd'⟩ u hu k' 0,
              hpot idx j ⟨d', hd'⟩ (u + Finsupp.single a 1) k' 0, if_pos rfl]
          · have hu1 : ¬ TauCeti.OddSquarefree p (u + Finsupp.single a 1) := by
              intro h1
              apply hu
              rw [TauCeti.oddSquarefree_iff] at h1 ⊢
              intro t ht
              exact le_trans (Nat.le_add_right (u t) (Finsupp.single a 1 t))
                (by simpa only [Finsupp.add_apply] using h1 t ht)
            rw [hcoef_zero (M idx j) ⟨d', hd'⟩ (u + Finsupp.single a 1) k' 1 hu1,
              hcoef_zero (Ymat idx j) ⟨d', hd'⟩ u k' 0 hu]
            ring
        · rw [dif_neg hd']
          have hzero : outP (d', k') u 0 = 0 := by
            dsimp only [outP]
            rw [hcol_eq j d' (u + Finsupp.single a 1) k' (0 - 1), dif_neg hd', smul_zero]
          rw [hzero, map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero, mul_zero]
      have houtP_left : b.repr (outP (d.val, k) m (-(n' : ℤ))) i =
          cScalar * ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (((m a : ℂ) + 1) * (-1 : ℂ) ^ TauCeti.koszulExponent p m (Finsupp.single a 1) *
              coefPow (M i j) d (m + Finsupp.single a 1) k (n' + 1))) := by
        have hz1 : -(n' : ℤ) - 1 = -(((n' + 1 : ℕ) : ℤ)) := by push_cast; ring
        have h1 : outP (d.val, k) m (-(n' : ℤ)) =
            (fourierLeftBulkCoefficient deg a m) •
              col j (d.val, k) (m + Finsupp.single a 1) (-(((n' + 1 : ℕ) : ℤ))) := by
          dsimp only [outP]
          rw [hz1]
        rw [h1]
        simpa only [Subtype.coe_eta] using hbulk_repr i d.val d.property m k n'
      have hconnj := (ordinaryFourierSolutionValue_connection_convolution
        (Y := Y) (L := NY × (NX × ℤ)) (J := K) deg expY (fun _ => (1 : ℂ)) A τ
        hcharAdd hexpAdd hexpFibFinite hA3 hA4 hτsupp hτ00 hparityτ
        (N := Fintype.card K) bFin degFin hbFin B cor hIn hexp0 hchar0
        (K := K) b δ hδ G (fun idx => hGsol' idx) j).1 a
      let Afun : (NX × ℤ) → (K →₀ ℕ) → H × H →+ H := fun _ m' =>
        AddMonoidHom.mk' (fun q => (fourierLeftBulkCoefficient deg a m') • q.1) (by
          intro q1 q2
          simp only [Prod.fst_add, smul_add])
      let signf : (K →₀ ℕ) → (K →₀ ℕ) → ℤ := fun u m' =>
        letI : Decidable (∀ idx, Odd (deg idx) → m' idx ≤ 1) := Classical.propDecidable _
        if u ≤ m' ∧ ∀ idx, Odd (deg idx) → m' idx ≤ 1 then
          bulkKoszulSign deg (u.toMultiset.sort ++ (m' - u).toMultiset.sort).get else 0
      have hsign_supp : ∀ u m' : K →₀ ℕ, signf u m' ≠ 0 → u ≤ m' := by
        intro u m' h
        dsimp only [signf] at h
        by_cases hcond : u ≤ m' ∧ ∀ idx, Odd (deg idx) → m' idx ≤ 1
        · exact hcond.1
        · rw [if_neg hcond] at h
          exact absurd rfl h
      have hF_solve : ∀ (l : NY × (NX × ℤ)) (m' : K →₀ ℕ) (z : ℤ),
          Afun (l.2 + P l.1) m' (G j l (m' + Finsupp.single a 1) (z - 1), G j l m' z) =
            ∑ᶠ s : ((NY × (NX × ℤ)) × (K →₀ ℕ)), signf s.2 m' •
              (∑ i', b.repr (Afun ((s.1).2 + P (s.1).1) s.2
                (G j s.1 (s.2 + Finsupp.single a 1) (0 - 1), G j s.1 s.2 0)) i' •
                G i' (l - s.1) (m' - s.2) z) := by
        intro l m' z
        simpa only [Afun, AddMonoidHom.mk'_apply, signf] using hconnj l m' z
      have hproj := projected_connection_convolution (B := NY) (L := NX) (J := K) (K := K) (V := H)
        DX e hEX_pos hEX_fin P b G signf hsign_supp hGfin j (Finsupp.single a 1) Afun hF_solve
      have hproj' : ∀ (l : NX × ℤ) (m' : K →₀ ℕ) (z : ℤ), outP l m' z =
          ∑ᶠ s : ((NX × ℤ) × (K →₀ ℕ)), signf s.2 m' •
            (∑ i', b.repr (outP s.1 s.2 0) i' • col i' (l - s.1) (m' - s.2) z) := by
        intro l m' z
        simpa only [outP, Afun, AddMonoidHom.mk'_apply] using hproj l m' z
      exact blowupBulk_succCoeff DX e hEX_pos hEX_fin p deg hpdeg b δ P M Ymat signf G hGfin
        a i j d m k n' hm cScalar hcScalar hsign_supp
        (fun u m' => by
          dsimp only [signf]
          by_cases hcond : u ≤ m' ∧ ∀ idx, Odd (deg idx) → m' idx ≤ 1 <;> simp [hcond])
        hcol_eq hrepr_col hout0 houtP_left hYconst hM_parity hproj'

end HodgeAtoms
