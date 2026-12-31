module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.single_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.image_congr

public section
open scoped Classical
namespace HodgeAtoms
open BlowupCoefficientRings

/-- The graph sends the chosen bulk coordinates to the formal variables
and the remaining coordinates to zero. -/
theorem novikovGraph_bulkVariables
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
      0 < m₀ → ∀ {J : Type} (ret : σ ↪ J) (u : J → A),
      (∀ (i : J) (c : QW) (I : σ →₀ ℕ),
        coneBulkCoefficient data c (mon I, ∅) (e (u i)) =
          if c = 0 ∧ ∃ j, ret j = i ∧ I = Finsupp.single j 1 then 1 else 0) →
      (∀ j, (u (ret j), MvPowerSeries.X j) ∈ G) ∧
      (∀ i, i ∉ Set.range ret → (u i, 0) ∈ G) := by
  intro mon G hG hm J ret u hu
  have hlc (n : ℤ) : lc n 1 = if n = 0 then 1 else 0 := by
    have h := hφ 1 ((m₀ : ℤ) * n)
    rw [map_one, ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left n (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hm))] at h
    rw [← h, HahnSeries.coeff_one]
    simp [Nat.ne_of_gt hm]
  constructor
  · intro j
    have hx (c : QW) (I : σ →₀ ℕ) (n : ℤ) :
        lc n (coneBulkCoefficient data c (mon I, ∅) (e (u (ret j)))) =
          if (c : Amb) = ι 0 ∧ I = Finsupp.single j 1 ∧ n = 0 then 1 else 0 := by
      have hzero : (c : Amb) = ι 0 ↔ c = 0 := by
        rw [map_zero]
        exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
      rw [hu (ret j) c I, hzero]
      simp only [ret.injective.eq_iff, exists_eq_left]
      by_cases hc : c = 0 <;> by_cases hi : I = Finsupp.single j 1 <;>
        by_cases hn : n = 0 <;> simp [hc, hi, hn, hlc]
    have h := novikovGraph_singleTerm data e lc m₀ φ hφ ι hι energy hb heven G hG hm
      (u (ret j)) (Finsupp.single j 1) 0 0 ⟨0, (map_zero ι).symm⟩ hx
    rwa [mul_zero, HahnSeries.single_zero_one, TauCeti.NovikovSeries.single_zero_one,
      ← MvPowerSeries.X_def] at h
  · intro i hi
    have hz (c : QW) (I : σ →₀ ℕ) :
        coneBulkCoefficient data c (mon I, ∅) (e (u i)) = 0 := by
      rw [hu i c I, ite_eq_right (fun h => hi ⟨h.2.choose, h.2.choose_spec.1⟩)]
    apply (hG _ _).mpr
    constructor
    · intro c I _
      rw [hz c I, map_zero]
    · have hzero := ((hG 0 0).mp G.zero_mem).2
      refine (IsNovikovImage.congr_coeff ?_).mp hzero
      intro I c k mb
      dsimp only [mb]
      rw [hz c I, map_zero, map_zero]

end HodgeAtoms
