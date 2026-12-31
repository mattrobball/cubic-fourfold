module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.bulk_variables

public section
open scoped TensorProduct Classical
namespace HodgeAtoms
open BlowupCoefficientRings

/-- The source coordinates represented by canonical bulk generators have
the specified variable images on the retained indices and vanish elsewhere. -/
theorem novikovGraph_presentedSource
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
      ∀ (b : {a : ℕ // 0 < a} → A) (j : J → {a : ℕ // 0 < a}), Function.Injective j →
      (∀ k, e (b k) = degreewiseCompletionCanonicalMap data.quotData
        (((1 : S₀) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ QW)) ⊗ₜ[ℂ] natBulkGenerator ℂ d k)) →
      u = (fun i => b (j i)) → Function.Injective hb → (∀ a, hb a = j (ret a)) →
      (∀ a, (u (ret a), MvPowerSeries.X a) ∈ G) ∧
      (∀ i, i ∉ Set.range ret → (u i, 0) ∈ G) := by
  intro mon G hG hm J ret u b j hj hgen hu hbi hret
  refine novikovGraph_bulkVariables data e lc m₀ φ hφ ι hι energy hb heven G hG hm ret u ?_
  intro i c I
  rw [hu, hgen]
  refine (retainedCoefficient_natBulkGenerator data hb hbi heven (j i) c I).trans ?_
  have heq (a : σ) : hb a = j i ↔ ret a = i := by rw [hret, hj.eq_iff]
  simp only [heq]

end HodgeAtoms
