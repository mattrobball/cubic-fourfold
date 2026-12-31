module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image

public section
open scoped Classical
namespace HodgeAtoms
open BlowupCoefficientRings

/-- On a family supported on the embedded curve classes, restriction identifies
the graph values on retained parameters and forces zero elsewhere. -/
theorem novikovGraph_parameterFamily
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb}
    {degM : QW →+ ℤ} {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ)
    (φ : S₀ →+* LaurentSeries ℂ)
    (hφ : ∀ y n, (φ y).coeff n = if (m₀ : ℤ) ∣ n then lc (n / m₀) y else 0)
    {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb)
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
      ∀ (π : A →ₐ[ℂ] A),
      (∀ x y, IsNovikovImage data lc m₀ ι energy hb heven (e (π x)) y ↔
        IsNovikovImage data lc m₀ ι energy hb heven (e x) y) →
      ∀ {J K : Type} (ret : J ↪ K) (u : K → A)
        (v : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)),
      (∀ i (c : QW), (¬ ∃ β, (c : Amb) = ι β) →
        ∀ I k, lc k (coneBulkCoefficient data c (mon I, ∅) (e (u i))) = 0) →
      (∀ j, IsNovikovImage data lc m₀ ι energy hb heven (e (π (u (ret j)))) (v j)) →
      (∀ i, i ∉ Set.range ret → π (u i) = 0) →
      (∀ j, (u (ret j), v j) ∈ G) ∧ (∀ i, i ∉ Set.range ret → (u i, 0) ∈ G) := by
  intro mon G hG π hπ J K ret u v hs hv hz
  have support (i : K) (c : QW) (I : σ →₀ ℕ) (hc : ∀ β, (c : Amb) ≠ ι β) :
      φ (coneBulkCoefficient data c (mon I, ∅) (e (u i))) = 0 := by
    apply HahnSeries.ext
    funext k
    rw [hφ, hs i c (fun ⟨β, h⟩ => hc β h) I (k / m₀), ite_self, HahnSeries.coeff_zero]
  refine ⟨fun j => (hG _ _).mpr ⟨support _, (hπ _ _).mp (hv j)⟩, fun i hi => ?_⟩
  refine (hG _ _).mpr ⟨support i, (hπ _ _).mp ?_⟩
  rw [hz i hi]
  exact ((hG 0 0).mp G.zero_mem).2

end HodgeAtoms
