module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Pulling back an exterior product along the diagonal gives the wedge. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.diagonal_pullback_wedge"]
theorem diagonalPullback_wedgeWith
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (Y : Type) [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
    [IsManifold (I.prod I) 1 (Y × Y)]
    {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {F₃ : Type} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (k l : ℕ)
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (alpha : TauCeti.SmoothForm I Y F₁ k)
    (beta : TauCeti.SmoothForm I Y F₂ l) :
    TauCeti.SmoothForm.mpullback (fun y : Y => (y, y))
          (contMDiff_id.prodMk contMDiff_id)
          (TauCeti.SmoothForm.wedgeWith μ
            (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst alpha)
            (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd beta)) =
        TauCeti.SmoothForm.wedgeWith μ alpha beta := by
  rw [TauCeti.SmoothForm.mpullback_wedgeWith]
  have left1 : TauCeti.SmoothForm.mpullback (fun y : Y => (y, y))
        (contMDiff_id.prodMk contMDiff_id)
        (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst alpha) = alpha := by
    rw [← LinearMap.comp_apply, ← TauCeti.SmoothForm.mpullback_comp]
    have hfun : (Prod.fst ∘ fun y : Y => (y, y)) = id := rfl
    rw [TauCeti.SmoothForm.mpullback_congr _ contMDiff_id hfun]
    simp
  have right1 : TauCeti.SmoothForm.mpullback (fun y : Y => (y, y))
        (contMDiff_id.prodMk contMDiff_id)
        (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd beta) = beta := by
    rw [← LinearMap.comp_apply, ← TauCeti.SmoothForm.mpullback_comp]
    have hfun : (Prod.snd ∘ fun y : Y => (y, y)) = id := rfl
    rw [TauCeti.SmoothForm.mpullback_congr _ contMDiff_id hfun]
    simp
  rw [left1, right1]

end HodgeAtoms
