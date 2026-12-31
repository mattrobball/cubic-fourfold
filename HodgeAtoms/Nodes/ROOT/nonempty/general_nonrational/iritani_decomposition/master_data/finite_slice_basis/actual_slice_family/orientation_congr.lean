module
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability

public noncomputable section
open CategoryTheory
namespace HodgeAtoms

/-- Equal charts and heterogeneously equal orientations give the same equivariant Gysin map. -/
theorem equivariantComplexGysinPushforward_congr_orientation {D W : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W] (k n : ℕ)
    [T2Space (borelApproximation D (k + 2))] [CompactSpace (borelApproximation D (k + 2))]
    [T2Space (borelApproximation W (k + 2))] [CompactSpace (borelApproximation W (k + 2))]
    (d₁ d₂ : ChartedSpace (Fin (2 * n) → ℝ) (borelApproximation D (k + 2)))
    (w₁ w₂ : ChartedSpace (Fin (2 * (n + 1)) → ℝ) (borelApproximation W (k + 2)))
    (oD₁ : letI := d₁; TauCeti.HomologicalOrientation (borelApproximation D (k + 2)) (Fin (2 * n) → ℝ) (2 * n))
    (oD₂ : letI := d₂; TauCeti.HomologicalOrientation (borelApproximation D (k + 2)) (Fin (2 * n) → ℝ) (2 * n))
    (oW₁ : letI := w₁; TauCeti.HomologicalOrientation (borelApproximation W (k + 2)) (Fin (2 * (n + 1)) → ℝ) (2 * (n + 1)))
    (oW₂ : letI := w₂; TauCeti.HomologicalOrientation (borelApproximation W (k + 2)) (Fin (2 * (n + 1)) → ℝ) (2 * (n + 1)))
    (hd : d₁ = d₂) (hw : w₁ = w₂) (hD : HEq oD₁ oD₂) (hW : HEq oW₁ oW₂)
    (j : C(D, W)) (hj : ∀ (t : ℂˣ) (x : D), j (t • x) = t • j x) :
    (letI := d₁; letI := w₁;
      equivariantComplexGysinPushforward k n oD₁ oW₁ j hj
        (finiteBorelCohomologyStability D k (k + 2) k (by omega) (by omega))) =
    (letI := d₂; letI := w₂;
      equivariantComplexGysinPushforward k n oD₂ oW₂ j hj
        (finiteBorelCohomologyStability D k (k + 2) k (by omega) (by omega))) := by
  subst d₂
  subst w₂
  have hD' : oD₁ = oD₂ := eq_of_heq hD
  have hW' : oW₁ = oW₂ := eq_of_heq hW
  subst oD₂
  subst oW₂
  rfl

end HodgeAtoms
