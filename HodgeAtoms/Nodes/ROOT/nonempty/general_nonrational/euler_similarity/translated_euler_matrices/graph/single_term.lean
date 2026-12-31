module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

public section

open scoped Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A single retained coefficient at class `ι b`, bulk exponent `J` and index `k`
gives the graph element with monomial `T^(m₀*k) Q^b t^J`. -/
theorem novikovGraph_singleTerm
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb}
    {degM : QW →+ ℤ} {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ)
    (φ : S₀ →+* LaurentSeries ℂ)
    (hφ : ∀ y n, (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0)
    {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb) (hι : Function.Injective ι)
    (energy : MY →+ ℝ)
    {σ : Type} (hb : σ → {a : ℕ // 0 < a})
    (heven : ∀ H, Even (d (hb H))) :
    let mon (I : σ →₀ ℕ) := I.mapDomain (fun H => (⟨hb H, heven H⟩ :
            {a : {n : ℕ // 0 < n} // Even (d a)}))
    ∀ (G : Subalgebra ℂ (A × MvPowerSeries σ
        (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))),
      (∀ x s, (x, s) ∈ G ↔
        (∀ (c : QW) (I : σ →₀ ℕ), (∀ β, (c : Amb) ≠ ι β) →
            φ (coneBulkCoefficient data c (mon I, ∅) (e x)) = 0) ∧
          IsNovikovImage data lc m₀ ι energy hb heven (e x) s) →
      0 < m₀ → ∀ (x : A) (J : σ →₀ ℕ) (b : MY) (k : ℤ),
      (∃ c : QW, (c : Amb) = ι b) →
      (∀ (c : QW) (I : σ →₀ ℕ) (n : ℤ),
        lc n (coneBulkCoefficient data c (mon I, ∅) (e x)) =
          if (c : Amb) = ι b ∧ I = J ∧ n = k then 1 else 0) →
      (x, MvPowerSeries.monomial J (TauCeti.NovikovSeries.single b
        (HahnSeries.single ((m₀ : ℤ) * k) (1 : ℂ)))) ∈ G := by
  intro mon G hG hm x J b k hbQ hx
  apply (hG x _).mpr
  constructor
  · intro c I hc
    apply HahnSeries.ext
    funext n
    rw [HahnSeries.coeff_zero, hφ]
    split
    · rw [hx, ite_eq_right (fun h => hc b h.1)]
    · rfl
  · intro I β n
    have hterm :
        ((MvPowerSeries.coeff I (MvPowerSeries.monomial J
          (TauCeti.NovikovSeries.single b (HahnSeries.single ((m₀ : ℤ) * k) (1 : ℂ)) :
            TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))).coeff β).coeff n =
          if β = b ∧ I = J ∧ n = (m₀ : ℤ) * k then 1 else 0 := by
      by_cases hI : I = J
      · rw [hI, MvPowerSeries.coeff_monomial_same]
        by_cases hβ : β = b
        · rw [hβ, TauCeti.NovikovSeries.coeff_single_same]
          by_cases he : n = (m₀ : ℤ) * k
          · rw [he, HahnSeries.coeff_single_same, ite_eq_left ⟨rfl, rfl, rfl⟩]
          · rw [HahnSeries.coeff_single_of_ne he, ite_eq_right (fun h => he h.2.2)]
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ, HahnSeries.coeff_zero,
            ite_eq_right (fun h => hβ h.1)]
      · rw [MvPowerSeries.coeff_monomial_ne hI, TauCeti.NovikovSeries.coeff_zero,
          HahnSeries.coeff_zero, ite_eq_right (fun h => hI h.2.1)]
    rw [hterm]
    by_cases h : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β
    · have hn : n / (m₀ : ℤ) = k ↔ n = (m₀ : ℤ) * k := by
        constructor
        · intro he
          rw [← he, Int.mul_ediv_cancel' h.1]
        · intro he
          rw [he, Int.mul_ediv_cancel_left k (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hm))]
      rw [dite_eq_left h, hx, h.2.choose_spec, hι.eq_iff]
      exact if_congr (and_congr_right' (and_congr_right' hn.symm)) rfl rfl
    · rw [dite_eq_right h, ite_eq_right]
      rintro ⟨rfl, _, hn⟩
      exact h ⟨⟨k, hn⟩, hbQ⟩

end HodgeAtoms
