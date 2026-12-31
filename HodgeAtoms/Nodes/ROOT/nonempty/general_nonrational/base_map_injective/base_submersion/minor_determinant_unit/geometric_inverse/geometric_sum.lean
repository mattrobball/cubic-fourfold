module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Algebra.Ring.GeomSum

public section

open scoped BigOperators

variable {M A : Type*} [AddCommMonoid M] [CommRing A]
variable (energy : M →+ ℝ)

/-- Geometric sum inverse for Novikov series with energy positive away from zero: under a
power-energy bound, the coefficientwise geometric sum inverts `1 - x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.minor_determinant_unit.geometric_inverse.geometric_sum"]
theorem geometric_sum (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    (x : TauCeti.NovikovSeries A M energy) (ε : ℝ)
    (hε : 0 < ε)
    (hbound : ∀ k : ℕ, ∀ β : M, (x ^ k).coeff β ≠ 0 →
      (k : ℝ) * ε ≤ energy β) :
    ∃ y : TauCeti.NovikovSeries A M energy, ∃ K : M → Finset ℕ,
      (∀ β k, k ∈ K β ↔ (k : ℝ) * ε ≤ energy β) ∧
      (∀ β, y.coeff β = ∑ k ∈ K β, (x ^ k).coeff β) ∧
      (1 - x) * y = 1 := by
  classical
  have fb : ∀ (a : TauCeti.NovikovSeries A M energy) (E : ℝ),
      Set.Finite {β : M | energy β ≤ E ∧ a.coeff β ≠ 0} := fun a E =>
    (a.finite_le E).subset fun _ h => ⟨h.2, h.1⟩
  have energy_nonneg : ∀ β : M, 0 ≤ energy β := by
    intro β
    by_cases hβ : β = 0
    · simp [hβ]
    · exact le_of_lt (positive β hβ)
  have hfin : ∀ β : M, Set.Finite {k : ℕ | (k : ℝ) * ε ≤ energy β} := by
    intro β
    obtain ⟨N, hN⟩ := exists_nat_gt (energy β / ε)
    apply Set.Finite.subset (Finset.finite_toSet (Finset.range (N + 1)))
    intro k hk
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at hk ⊢
    have hkle : (k : ℝ) ≤ energy β / ε := (le_div_iff₀ hε).mpr hk
    have hlt : (k : ℝ) < (N : ℝ) := lt_of_le_of_lt hkle hN
    have hlt' : k < N := by exact_mod_cast hlt
    omega
  let K : M → Finset ℕ := fun β => (hfin β).toFinset
  have hKmem : ∀ β k, k ∈ K β ↔ (k : ℝ) * ε ≤ energy β := by
    intro β k
    simp only [K, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have yfinite : ∀ E : ℝ,
      Set.Finite
        {β : M | energy β ≤ E ∧ (∑ k ∈ K β, (x ^ k).coeff β) ≠ 0} := by
    intro E
    by_cases hE : E < 0
    · apply Set.Finite.subset Set.finite_empty
      intro β hβ
      exfalso
      simp only [Set.mem_ofPred_eq] at hβ
      have hnn := energy_nonneg β
      linarith
    · have hE0 : 0 ≤ E := le_of_not_gt hE
      obtain ⟨N, hN⟩ := exists_nat_gt (E / ε)
      apply Set.Finite.subset
        (Finset.finite_toSet
          ((Finset.range (N + 1)).biUnion
            (fun k => (fb (x ^ k) E).toFinset)))
      intro β hβ
      simp only [Set.mem_ofPred_eq] at hβ
      rcases hβ with ⟨hβE, hβne⟩
      have hex : ∃ k ∈ K β, (x ^ k).coeff β ≠ 0 := by
        by_contra hn
        apply hβne
        apply Finset.sum_eq_zero
        intro k hk
        by_contra hkn
        exact hn ⟨k, hk, hkn⟩
      rcases hex with ⟨k, hkK, hkne⟩
      have hkbound : (k : ℝ) * ε ≤ E :=
        le_trans ((hKmem β k).mp hkK) hβE
      have hkN : k < N + 1 := by
        have h1 : (k : ℝ) ≤ E / ε := (le_div_iff₀ hε).mpr hkbound
        have h2 : (k : ℝ) < (N : ℝ) := lt_of_le_of_lt h1 hN
        have h3 : k < N := by exact_mod_cast h2
        omega
      simp only [Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion,
        Set.mem_Iio]
      refine ⟨k, hkN, ?_⟩
      exact (fb (x ^ k) E).mem_toFinset.mpr ⟨hβE, hkne⟩
  let y : TauCeti.NovikovSeries A M energy :=
    ⟨fun β => ∑ k ∈ K β, (x ^ k).coeff β, fun C =>
      (yfinite C).subset fun _ h => ⟨h.2.le, h.1⟩⟩
  have ycoeff : ∀ β, y.coeff β = ∑ k ∈ K β, (x ^ k).coeff β :=
    fun β => rfl
  have energy_le_of_add : ∀ p : M × M, ∀ δ : M, p.1 + p.2 = δ → energy p.2 ≤ energy δ := by
    intro p δ hsum
    calc energy p.2 ≤ energy p.1 + energy p.2 :=
          le_add_of_nonneg_left (energy_nonneg p.1)
      _ = energy (p.1 + p.2) := by rw [energy.map_add]
      _ = energy δ := by rw [hsum]
  have agree_mul : ∀ (c a b : TauCeti.NovikovSeries A M energy)
      (δ : M),
      (∀ γ, energy γ ≤ energy δ → a.coeff γ = b.coeff γ) →
      (c * a).coeff δ = (c * b).coeff δ := by
    intro c a b δ hagree
    let u := (TauCeti.NovikovSeries.finite_setOf_add_eq c a δ).toFinset ∪
      (TauCeti.NovikovSeries.finite_setOf_add_eq c b δ).toFinset
    have hu : ∀ p ∈ u, p.1 + p.2 = δ := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp <;>
        exact ((Set.Finite.mem_toFinset _).mp hp).1
    rw [TauCeti.NovikovSeries.coeff_mul_eq_sum (s := u) hu (fun v w hvw hv hw =>
        Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨hvw, hv, hw⟩)),
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := u) hu (fun v w hvw hv hw =>
        Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨hvw, hv, hw⟩))]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hagree p.2 (energy_le_of_add p δ (hu p hp))]
  have key : ∀ β : M, ((1 - x) * y).coeff β =
      (1 : TauCeti.NovikovSeries A M energy).coeff β := by
    intro β
    obtain ⟨N, hN⟩ := exists_nat_gt (energy β / ε)
    have hNgt : energy β < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have hxN : (x ^ N).coeff β = 0 := by
      by_contra hne
      have hle := hbound N β hne
      linarith
    let Y : TauCeti.NovikovSeries A M energy :=
      ∑ k ∈ Finset.range (N + 1), x ^ k
    have hagree : ∀ γ : M, energy γ ≤ energy β →
        y.coeff γ = Y.coeff γ := by
      intro γ hγ
      rw [ycoeff γ, TauCeti.NovikovSeries.coeff_sum]
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_range]
        have hkle : (k : ℝ) * ε ≤ energy β :=
          le_trans ((hKmem γ k).mp hk) hγ
        have hlt : (k : ℝ) < ((N + 1 : ℕ) : ℝ) := by
          have h1 : (k : ℝ) * ε < (N : ℝ) * ε :=
            lt_of_le_of_lt hkle hNgt
          have h2 : (k : ℝ) < (N : ℝ) := by
            rcases lt_trichotomy (k : ℝ) (N : ℝ) with h | h | h
            · exact h
            · exfalso; rw [h] at h1; linarith
            · exfalso
              have hle : (N : ℝ) * ε ≤ (k : ℝ) * ε :=
                mul_le_mul_of_nonneg_right (le_of_lt h) (le_of_lt hε)
              linarith
          have h3 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by
            have h4 : ((N : ℕ) : ℝ) = (N : ℝ) := by simp
            rw [← h4]
            simp [Nat.cast_add, Nat.cast_one]
          exact lt_trans h2 h3
        have hlt' : k < N + 1 := by exact_mod_cast hlt
        exact hlt'
      · intro k hk hkn
        by_contra hne
        apply hkn
        rw [hKmem]
        exact hbound k γ hne
    have hteles : (1 - x) * Y = 1 - x ^ (N + 1) := by
      have h := geom_sum_mul x (N + 1)
      calc (1 - x) * Y = Y * (1 - x) := mul_comm _ _
        _ = Y * (-(x - 1)) := by congr 1; ring
        _ = -(Y * (x - 1)) := by ring
        _ = -((∑ i ∈ Finset.range (N + 1), x ^ i) * (x - 1)) := rfl
        _ = -(x ^ (N + 1) - 1) := by rw [h]
        _ = 1 - x ^ (N + 1) := by ring
    have hN1gt : energy β < ((N + 1 : ℕ) : ℝ) * ε := by
      have hle : (N : ℝ) * ε ≤ ((N + 1 : ℕ) : ℝ) * ε := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hε)
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
          simp [Nat.cast_add, Nat.cast_one]
        rw [hcast]
        linarith
      exact lt_of_lt_of_le hNgt hle
    have hxN1 : (x ^ (N + 1)).coeff β = 0 := by
      by_contra hne
      have hle := hbound (N + 1) β hne
      linarith
    have hsub_coeff : ∀ γ : M, (1 - x ^ (N + 1)).coeff γ =
        (1 : TauCeti.NovikovSeries A M energy).coeff γ -
          (x ^ (N + 1)).coeff γ := fun γ => TauCeti.NovikovSeries.coeff_sub _ _ γ
    calc ((1 - x) * y).coeff β = ((1 - x) * Y).coeff β :=
          agree_mul (1 - x) y Y β hagree
      _ = (1 - x ^ (N + 1)).coeff β := by rw [hteles]
      _ = (1 : TauCeti.NovikovSeries A M energy).coeff β -
          (x ^ (N + 1)).coeff β := hsub_coeff β
      _ = (1 : TauCeti.NovikovSeries A M energy).coeff β := by
        rw [hxN1, sub_zero]
  refine ⟨y, K, hKmem, ycoeff, TauCeti.NovikovSeries.ext key⟩
