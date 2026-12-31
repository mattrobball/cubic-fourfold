module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex

public section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The complex Hodge Laplacian commutes with the exterior derivative below the top degree. -/
@[blueprint "complex_hodge_laplacian_exterior_derivative"]
theorem complexHodgeLaplacian_exteriorDerivative
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    {m k l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + (l + 1) = m) (hnext : k + 1 + l = m) (φ : SmoothForm I M ℂ k) :
    complexMextDerivₗ I k (SmoothForm.complexHodgeLaplacian o hkl φ) =
      SmoothForm.complexHodgeLaplacian o hnext (complexMextDerivₗ I k φ) := by
  have hReal : (mextDerivₗ I k (F := ℝ) ∘ₗ SmoothForm.hodgeLaplacian o hkl) =
      (SmoothForm.hodgeLaplacian o hnext ∘ₗ mextDerivₗ I k) := by
    apply LinearMap.ext
    intro η
    simp only [LinearMap.comp_apply]
    have dSq (j : ℕ) (ξ : SmoothForm I M ℝ j) :
        mextDerivₗ I (j + 1) (mextDerivₗ I j ξ) = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I (F := ℝ) j) ξ
    cases k with
    | zero =>
      rw [SmoothForm.hodgeLaplacian_zero_add_one o hkl hnext]
      cases l with
      | zero => rw [SmoothForm.hodgeLaplacian_add_one_zero]
      | succ l =>
        rw [SmoothForm.hodgeLaplacian_add_one_add_one o hnext (by omega : 1 + 1 + l = m)]
        simp only [dSq, map_zero, zero_add]
    | succ k =>
      rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl hnext]
      simp only [map_add, dSq, add_zero]
      cases l with
      | zero => rw [SmoothForm.hodgeLaplacian_add_one_zero]
      | succ l =>
        rw [SmoothForm.hodgeLaplacian_add_one_add_one o hnext (by omega : k + 1 + 1 + 1 + l = m)]
        simp only [dSq, map_zero, zero_add]
  have hComplex (j : ℕ) : complexMextDerivₗ I (M := M) j =
      SmoothForm.complexifyₗ (mextDerivₗ I j) :=
    (SmoothForm.eq_complexifyₗ_iff _ _).mpr fun η => by
      rw [complexMextDerivₗ_apply, SmoothForm.mextDerivₗ_mapCoeff]
  have h := congrArg SmoothForm.complexifyₗ hReal
  rw [SmoothForm.complexifyₗ_comp, SmoothForm.complexifyₗ_comp, ← hComplex,
    ← SmoothForm.complexHodgeLaplacian_def, ← SmoothForm.complexHodgeLaplacian_def] at h
  exact LinearMap.congr_fun h φ

end HodgeAtoms
