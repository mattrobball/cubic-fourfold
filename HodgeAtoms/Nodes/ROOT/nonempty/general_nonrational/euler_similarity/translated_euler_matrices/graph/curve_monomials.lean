module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.novikov_to_bulk_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler_curve_monomial_zfree_novikov_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.curve_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial

public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical
namespace HodgeAtoms
open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

attribute [local irreducible] actualZBulkSeriesRing

/-- A coefficient identity on the scalar Novikov ring determines the images
of all curve monomials after passing to the signed bulk ring. -/
theorem novikovGraph_curveMonomials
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
      (∀ b : MY, ∃ c : QW, (c : Amb) = ι b) →
      ∀ (Y : SmoothProjectiveComplexVariety)
        (E : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (hE : IsAmple Y.scheme E)
        (L : ℕ) (v : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
          Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
        (a : Fin (L + 1) → ℕ) (ha : ∀ i, ∃ x, v i = DirectSum.of _ (a i) x)
        (hu : v 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
          (TopCat.of (ComplexPoint Y.over))))
        (F : actualZBulkSeriesRing Y E hE L v a ha hu →+* A)
        (p : ↥(effectiveNumericalCurveClasses Y.over.hom) → Amb)
        (q : ↥(effectiveNumericalCurveClasses Y.over.hom) → ℤ)
        (b : ↥(effectiveNumericalCurveClasses Y.over.hom) → MY)
        (w : ↥(effectiveNumericalCurveClasses Y.over.hom) → ℤ),
      (∀ δ, ι (b δ) = p δ) → (∀ δ, (m₀ : ℤ) * q δ = w δ) →
      (∀ (f : novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) E hE)
          (c : QW) (I : σ →₀ ℕ) (k : ℤ),
        lc k (coneBulkCoefficient data c (mon I, ∅)
          (e (F ((actualNovikovToBulk Y E hE L v a ha hu).hom f)))) =
          ∑ᶠ δ : ↥(effectiveNumericalCurveClasses Y.over.hom),
            if (c : Amb) = p δ ∧ (mon I, (∅ : Finset
              {i : {n : ℕ // 0 < n} // Odd (d i)})) = (0, ∅) ∧
              (0 : ℕ) = 0 ∧ k = q δ then f.val.coeff δ else 0) →
      ∀ δ, (F (actualZBulkCurveMonomial Y E hE L v a ha hu δ),
        MvPowerSeries.C (TauCeti.NovikovSeries.single (b δ)
          (HahnSeries.single (w δ) (1 : ℂ)))) ∈ G := by
  intro mon G hG hm hbi hmem Y E hE L v a ha hu F p q b w hp hw hcoeff δ
  have hs := novikovSingle_one_mem_novikovRing Y E hE δ
  let f : novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) E hE := ⟨_, hs⟩
  rw [← actualNovikovToBulk_hom_single Y E hE L v a ha hu δ hs]
  exact novikovGraph_curveTerm data e lc m₀ φ hφ ι hι energy hb heven G hG hm hbi
    δ f.val.coeff p q (F ((actualNovikovToBulk Y E hE L v a ha hu).hom f)) (b δ) (w δ)
    (TauCeti.NovikovSeries.coeff_single_same δ (1 : ℂ))
    (fun _ h => TauCeti.NovikovSeries.coeff_single_of_ne h (1 : ℂ))
    (hp δ) (hmem (b δ)) (hw δ) (hcoeff f)

end HodgeAtoms
