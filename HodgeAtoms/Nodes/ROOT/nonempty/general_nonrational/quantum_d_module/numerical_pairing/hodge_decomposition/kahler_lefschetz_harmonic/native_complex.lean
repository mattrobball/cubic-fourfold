module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Identities
public import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff

public section

open TauCeti Bundle
open scoped ContDiff Manifold RealInnerProductSpace

namespace HodgeAtoms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {m k l l' : ℕ}

/-- Right wedge by a native Kähler two-form preserves the native complex harmonic spaces. -/
@[blueprint "kahler_lefschetz_preserves_harmonic.native_complex"]
theorem nativeComplexLefschetz_mem_harmonic (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hJ : J.IsIntegrable) (hσ : σ.IsClosed)
    (hg : ∀ x (v w : TangentSpace I x), ⟪v, w⟫ = σ.eval₂ x v (J x w))
    (hkl : k + l = m) (hkl' : k + 2 + l' = m) (α : SmoothForm I M ℂ k)
    (hα : α ∈ SymplecticGeometry.complexHarmonicForms o hkl) :
    SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α
      (SmoothForm.mapCoeff Complex.ofRealCLM σ) ∈
        SymplecticGeometry.complexHarmonicForms o hkl' := by
  have coefficient (χ : ℂ →L[ℝ] ℝ) :
      SmoothForm.mapCoeff χ (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α
        (SmoothForm.mapCoeff Complex.ofRealCLM σ)) =
          σ.lefschetz (SmoothForm.mapCoeff χ α) := by
    rw [SmoothForm.wedgeWith_mapCoeff_right, σ.lefschetz_apply, SmoothForm.wedge_def]
    have hpair (a : ℂ) (b : ℝ) : χ (a * (b : ℂ)) = χ a * b := by
      rw [mul_comm a]
      change χ (b • a) = _
      rw [χ.map_smul, smul_eq_mul, mul_comm]
    simpa only [SmoothForm.mapCoeff_id, LinearMap.id_apply] using
      SmoothForm.mapCoeff_wedgeWith
        ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp (ContinuousLinearMap.id ℝ ℂ) Complex.ofRealCLM)
        (ContinuousLinearMap.mul ℝ ℝ) χ (ContinuousLinearMap.id ℝ ℝ) χ
        (fun a b ↦ hpair a b) α σ
  have realHarmonic (β : SmoothForm I M ℝ k) (hβ : β ∈ harmonicForms o hkl) :
      σ.lefschetz β ∈ harmonicForms o hkl' := by
    have hd := (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp
      (harmonicForms_le_closedForms o hkl hβ)
    have hJβ := SmoothForm.realAlternatingDerivation_mem_harmonicForms o hJ hσ hg hkl hβ
    have hdJ := (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp
      (harmonicForms_le_closedForms o hkl hJβ)
    have hdL : mextDerivₗ I (k + 2) (σ.lefschetz β) = 0 := by
      rw [σ.mextDerivₗ_lefschetz hσ, hd, _root_.map_zero]
    cases k with
    | zero =>
      exact (mem_harmonicForms_add_one_iff o hkl' _).mpr
        ⟨hdL, by rw [SmoothTwoForm.codifferential_lefschetz o hJ hσ hg hkl', hd, _root_.map_zero]⟩
    | succ k =>
      refine (mem_harmonicForms_add_one_iff o hkl' _).mpr ⟨hdL, ?_⟩
      have hcomm := SmoothTwoForm.lefschetz_codifferential_sub o hJ hσ hg hkl hkl' β
      rw [codifferential_eq_zero_of_mem_harmonicForms o hkl hβ, _root_.map_zero, hd, _root_.map_zero, hdJ,
        sub_zero, neg_zero, zero_sub, neg_eq_zero] at hcomm
      exact hcomm
  obtain ⟨hre, him⟩ :=
    (SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart o hkl α).mp hα
  rw [SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart,
    coefficient, coefficient]
  exact ⟨realHarmonic _ hre, realHarmonic _ him⟩

end HodgeAtoms
