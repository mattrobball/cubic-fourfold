module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The exterior product of two closed complex forms is closed, on the product manifold. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.exterior_product_exists"]
theorem exteriorProduct_exists
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type} [TopologicalSpace H]
    {H' : Type} [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    (k l : ℕ)
    (alpha : TauCeti.complexClosedForms I M k)
    (beta : TauCeti.complexClosedForms J N l) :
    ∃ theta : TauCeti.complexClosedForms (I.prod J) (M × N) (k + l),
      (theta : TauCeti.SmoothForm (I.prod J) (M × N) ℂ (k + l)) =
        TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
            (alpha : TauCeti.SmoothForm I M ℂ k))
          (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
            (beta : TauCeti.SmoothForm J N ℂ l)) := by
  refine ⟨⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
    (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
      (alpha : TauCeti.SmoothForm I M ℂ k))
    (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
      (beta : TauCeti.SmoothForm J N ℂ l)), ?_⟩, rfl⟩
  rw [TauCeti.mem_complexClosedForms]
  have hα := alpha.2
  rw [TauCeti.mem_complexClosedForms] at hα
  have hβ := beta.2
  rw [TauCeti.mem_complexClosedForms] at hβ
  have h1 : TauCeti.mextDerivₗ (I.prod J) (M := M × N) k
      (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
        (alpha : TauCeti.SmoothForm I M ℂ k)) = 0 := by
    rw [TauCeti.SmoothForm.mextDerivₗ_mpullback, hα, map_zero]
  have h2 : TauCeti.mextDerivₗ (I.prod J) (M := M × N) l
      (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
        (beta : TauCeti.SmoothForm J N ℂ l)) = 0 := by
    rw [TauCeti.SmoothForm.mextDerivₗ_mpullback, hβ, map_zero]
  rw [TauCeti.SmoothForm.mextDerivₗ_wedgeWith, h1, h2]
  simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

end HodgeAtoms
