module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion.api

public section

namespace HodgeAtoms

open BlowupCoefficientRings

attribute [local irreducible] coneBulkCoefficient

/-- At the zero curve class the lift in the cone is zero. Only Laurent powers divisible
by the ramification step can contribute, at every bulk monomial. -/
theorem IsNovikovImage.coeff_curve_zero
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {A : Type} [AddCommMonoid A] {C : AddSubmonoid A} {deg : C →+ ℤ}
    {wt : C →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    {data : ConeBulkCompletionData ℂ S₀ GS C deg wt d}
    {lc : ℤ → S₀ →ₗ[ℂ] ℂ} {m₀ : ℕ}
    {M : Type} [AddCommMonoid M] {emb : M →+ A} {energy : M →+ ℝ}
    {σ : Type} {hb : σ → {k : ℕ // 0 < k}} {heven : ∀ i, Even (d (hb i))}
    {x : degreewiseBulkCoordinateCompletion (ConeBulkCompletionData.quotientData data)}
    {s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) M energy)}
    (h : IsNovikovImage (GS := GS) (degM := deg) (wt := wt) (d := d) data lc m₀ emb energy hb heven x s) (I : σ →₀ ℕ) (n : ℤ) :
    ((MvPowerSeries.coeff I s).coeff 0).coeff n =
      if (m₀ : ℤ) ∣ n then
        lc (n / m₀) (coneBulkCoefficient (GS := GS) (degM := deg) (wt := wt) (d := d) data 0
          (I.mapDomain (fun i => (⟨hb i, heven i⟩ : {a : {k : ℕ // 0 < k} // Even (d a)})), ∅) x)
      else 0 := by
  rw [h I 0 n]
  split
  next hp =>
    rw [if_pos hp.1]
    have hc : hp.2.choose = (0 : C) := Subtype.ext (hp.2.choose_spec.trans (map_zero emb))
    rw [hc]
  next hp =>
    have hd : ¬ (m₀ : ℤ) ∣ n := fun hdiv => hp ⟨hdiv, 0, (map_zero emb).symm⟩
    rw [if_neg hd]

/-- A Laurent support condition on the source coefficients is multiplied by the
ramification step when read in the target Laurent variable. -/
theorem IsNovikovImage.coeff_eq_zero_of_not_dvd
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {A : Type} [AddCommMonoid A] {C : AddSubmonoid A} {deg : C →+ ℤ}
    {wt : C →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    {data : ConeBulkCompletionData ℂ S₀ GS C deg wt d}
    {lc : ℤ → S₀ →ₗ[ℂ] ℂ} {m₀ : ℕ}
    {M : Type} [AddCommMonoid M] {emb : M →+ A} {energy : M →+ ℝ}
    {σ : Type} {hb : σ → {k : ℕ // 0 < k}} {heven : ∀ i, Even (d (hb i))}
    {x : degreewiseBulkCoordinateCompletion (ConeBulkCompletionData.quotientData data)}
    {s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) M energy)}
    (h : IsNovikovImage (GS := GS) (degM := deg) (wt := wt) (d := d) data lc m₀ emb energy hb heven x s) (I : σ →₀ ℕ) (β : M) (d₀ : ℤ)
    (hsupp : ∀ (c : C), (c : A) = emb β → ∀ k : ℤ, ¬ d₀ ∣ k →
      lc k (coneBulkCoefficient (GS := GS) (degM := deg) (wt := wt) (d := d) data c
        (I.mapDomain (fun i => (⟨hb i, heven i⟩ : {a : {k : ℕ // 0 < k} // Even (d a)})), ∅) x) = 0)
    (n : ℤ) (hn : ¬ ((m₀ : ℤ) * d₀) ∣ n) :
    ((MvPowerSeries.coeff I s).coeff β).coeff n = 0 := by
  rw [h I β n]
  split
  next hp =>
    apply hsupp hp.2.choose hp.2.choose_spec (n / m₀)
    rintro ⟨l, hl⟩
    apply hn
    refine ⟨l, ?_⟩
    calc n = (m₀ : ℤ) * (n / m₀) := (Int.mul_ediv_cancel' hp.1).symm
         _ = ((m₀ : ℤ) * d₀) * l := by rw [hl, mul_assoc]
  next => rfl

end HodgeAtoms
