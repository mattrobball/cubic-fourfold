module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.laurent_coefficient_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.support_divisibility

public section

open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- For an even degree homogeneous element of the cone-bulk completion over the blowup
Laurent ring, a Novikov image is supported on exponents divisible by `N / (r - 1)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.support_of_ramification"]
theorem support_of_ramification
    {r : ℕ} (hr : 2 ≤ r) {N : ℕ} (hN : 0 < N)
    (hdiv : ramificationIndex (r : ℤ) (by exact_mod_cast hr) ∣ N)
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ)
    (hlc_zero : ∀ (w k : ℤ) (y : S₀),
      y ∈ GS w → w ≠ k * (if Even (r : ℤ) then (-2 : ℤ) else -1) → lc k y = 0)
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb}
    {degQ : QW →+ ℤ} {wt : QW →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degQ wt db)
    {MY : Type} [AddCommMonoid MY] (emb : MY →+ Amb) (energy : MY →+ ℝ)
    {σt : Type} (hb : σt → {a : ℕ // 0 < a}) (heven : ∀ H, Even (db (hb H)))
    (x : degreewiseBulkCoordinateCompletion data.quotData)
    (w : ℤ) (hx : ∀ u : ℤ, u ≠ w → degreewiseCompletionComponent data.quotData x u = 0)
    (hw_even : Even w) (hdegQ_even : ∀ c : QW, Even (degQ c))
    (s : MvPowerSeries σt (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (hs : IsNovikovImage data lc
      (N / ramificationIndex (r : ℤ) (by exact_mod_cast hr)) emb energy hb heven x s) :
    ∀ (J : σt →₀ ℕ) (β : MY) (t : ℤ), ¬ ((N / (r - 1) : ℕ) : ℤ) ∣ t →
      ((MvPowerSeries.coeff J s).coeff β).coeff t = 0 := by
  have h𝔰 : (if Even r then r - 1 else 2 * (r - 1) : ℕ)
      = ramificationIndex (r : ℤ) (by exact_mod_cast hr) := by
    have key := ramificationIndex_natCast (r := (r : ℤ)) (hr := by exact_mod_cast hr)
    have h1 : (1 : ℕ) ≤ r := by omega
    by_cases hE : Even r
    · have hE' : Even (r : ℤ) := by
        obtain ⟨k, hk⟩ := hE
        exact ⟨(k : ℤ), by rw [hk]; push_cast; ring⟩
      rw [if_pos hE]
      rw [if_pos hE'] at key
      have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub h1
      rw [← hcast] at key
      exact (Int.ofNat_inj.mp key).symm
    · have hE' : ¬ Even (r : ℤ) := by
        rintro ⟨k, hk⟩
        have h2r : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        have hk0 : 0 ≤ k := by omega
        exact hE ⟨k.toNat, by omega⟩
      rw [if_neg hE]
      rw [if_neg hE'] at key
      have hcast : ((2 * (r - 1) : ℕ) : ℤ) = 2 * ((r : ℤ) - 1) := by
        push_cast [Nat.cast_sub h1]; ring
      rw [← hcast] at key
      exact (Int.ofNat_inj.mp key).symm
  have h𝔰pos : 0 < ramificationIndex (r : ℤ) (by exact_mod_cast hr) := by
    rw [← h𝔰]
    split_ifs <;> omega
  have hm₀ : 0 < N / ramificationIndex (r : ℤ) (by exact_mod_cast hr) :=
    Nat.div_pos (Nat.le_of_dvd hN hdiv) h𝔰pos
  have hcase : N / ramificationIndex (r : ℤ) (by exact_mod_cast hr) = N / (r - 1) ∨
      (N / (r - 1) = 2 * (N / ramificationIndex (r : ℤ) (by exact_mod_cast hr)) ∧
        (if Even (r : ℤ) then (-2 : ℤ) else -1) = -1) := by
    by_cases hE : Even r
    · left
      have h := h𝔰
      rw [if_pos hE] at h
      rw [← h]
    · right
      have hE' : ¬ Even (r : ℤ) := by
        rintro ⟨k, hk⟩
        have h2r : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        have hk0 : 0 ≤ k := by omega
        exact hE ⟨k.toNat, by omega⟩
      have hval : ramificationIndex (r : ℤ) (by exact_mod_cast hr) = 2 * (r - 1) := by
        have h := h𝔰
        rw [if_neg hE] at h
        exact h.symm
      have hd : 0 < r - 1 := by omega
      obtain ⟨q, hq⟩ := hdiv
      have hq2 : N = (2 * (r - 1)) * q := by
        rw [hq, hval]
      have hm : N / (2 * (r - 1)) = q := by
        rw [hq2]
        exact Nat.mul_div_cancel_left q (by omega : 0 < 2 * (r - 1))
      have hM : N / (r - 1) = 2 * q := by
        have hq'' : N = (r - 1) * (2 * q) := by rw [hq2]; ring
        rw [hq'']
        exact Nat.mul_div_cancel_left (2 * q) hd
      constructor
      · rw [hval, hM, hm]
      · exact if_neg hE'
  exact novikovImage_coeff_eq_zero_of_not_dvd
    (degA := if Even (r : ℤ) then (-2 : ℤ) else -1)
    (lc := lc) hlc_zero (data := data)
    (embY := emb) (energyY := energy) (hb := hb) (heven := heven)
    (m₀ := N / ramificationIndex (r : ℤ) (by exact_mod_cast hr))
    hm₀ (M := N / (r - 1)) hcase x w hx hw_even hdegQ_even s hs

end HodgeAtoms
