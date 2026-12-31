module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex

public section

open Bundle TauCeti SymplecticGeometry
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- Coefficient conjugation preserves harmonicity on native smooth complex-valued forms. -/
@[blueprint "primitive_form_real_representative_harmonic_conj_native"]
theorem HodgeAtoms.primitiveHarmonicConj_native (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) {φ : SmoothForm I M ℂ k} (hφ : φ ∈ complexHarmonicForms o hkl) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ ∈ complexHarmonicForms o hkl := by
  rw [mem_complexHarmonicForms_iff_realPart_imaginaryPart] at hφ ⊢
  have hre :
      SmoothForm.mapCoeff Complex.reCLM
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) =
      SmoothForm.mapCoeff Complex.reCLM φ := by
    ext x v
    simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have him :
      SmoothForm.mapCoeff Complex.imCLM
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ) =
      - SmoothForm.mapCoeff Complex.imCLM φ := by
    ext x v
    simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  exact ⟨hre.symm ▸ hφ.1, him.symm ▸ (harmonicForms o hkl).neg_mem hφ.2⟩
