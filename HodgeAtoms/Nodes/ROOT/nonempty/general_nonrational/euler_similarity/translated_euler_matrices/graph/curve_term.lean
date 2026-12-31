module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.single_term

public section
open scoped Classical
namespace HodgeAtoms
open BlowupCoefficientRings

/-- A curve coordinate whose Laurent coefficients are obtained by pushing
forward a single Novikov term represents the corresponding constant series.
The map of curve classes need not be injective. -/
theorem novikovGraph_curveTerm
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
      0 < m₀ → Function.Injective hb →
      ∀ {D : Type} (δ : D) (terms : D → ℂ) (push : D → Amb) (laur : D → ℤ)
        (x : A) (b : MY) (w : ℤ),
      terms δ = 1 → (∀ δ' : D, δ' ≠ δ → terms δ' = 0) →
      ι b = push δ → (∃ c : QW, (c : Amb) = ι b) → (m₀ : ℤ) * laur δ = w →
      (∀ (c : QW) (I : σ →₀ ℕ) (k : ℤ),
        lc k (coneBulkCoefficient data c (mon I, ∅) (e x)) =
          ∑ᶠ δ' : D, if (c : Amb) = push δ' ∧ (mon I, (∅ : Finset
            {a : {n : ℕ // 0 < n} // Odd (d a)})) = (0, ∅) ∧
              (0 : ℕ) = 0 ∧ k = laur δ' then terms δ' else 0) →
      (x, MvPowerSeries.C (TauCeti.NovikovSeries.single b
        (HahnSeries.single w (1 : ℂ)))) ∈ G := by
  intro mon G hG hm hbi D δ terms push laur x b w hδ hother hbδ hc hw hx
  have hinj : Function.Injective (fun i => (⟨hb i, heven i⟩ :
      {a : {n : ℕ // 0 < n} // Even (d a)})) :=
    fun _ _ hij => hbi (congrArg Subtype.val hij)
  have hmon (I : σ →₀ ℕ) : mon I = 0 ↔ I = 0 := by
    have hzero : mon 0 = 0 := Finsupp.mapDomain_zero
    exact ⟨fun h => Finsupp.mapDomain_injective hinj (h.trans hzero.symm),
      fun h => h.symm ▸ hzero⟩
  have hs (c : QW) (I : σ →₀ ℕ) (k : ℤ) :
      lc k (coneBulkCoefficient data c (mon I, ∅) (e x)) =
        if (c : Amb) = ι b ∧ I = 0 ∧ k = laur δ then 1 else 0 := by
    rw [hx, finsum_eq_single _ δ]
    · simp only [hδ, Prod.mk.injEq, hmon, true_and, and_true, hbδ]
    · intro δ' hne
      rw [hother δ' hne, ite_self]
  have h := novikovGraph_singleTerm data e lc m₀ φ hφ ι hι energy hb heven G hG hm
    x 0 b (laur δ) hc hs
  rwa [hw, MvPowerSeries.monomial_zero_eq_C_apply] at h

end HodgeAtoms
