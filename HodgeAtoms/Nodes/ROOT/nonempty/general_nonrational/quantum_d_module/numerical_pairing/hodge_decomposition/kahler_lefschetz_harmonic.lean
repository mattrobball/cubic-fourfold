module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_lefschetz_wedge_orthogonal.native_harmonic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_lefschetz_wedge_closed.kahler_lefschetz_wedge_closed_native_wedge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData.api

public section

open TauCeti Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

universe u

/-- On a compact Hausdorff second-countable complex manifold `M` with a Kähler form `σ`, wedging
with `σ` (with complex coefficients) maps every de Rham harmonic smooth complex `k`-form for the
metric of `σ` to a de Rham harmonic smooth complex `(2 + k)`-form. -/
@[blueprint "kahler_lefschetz_preserves_harmonic"]
theorem kahlerLefschetz_preserves_harmonic
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)) (k : ℕ)
    (α : (smoothKForms (E := E) M).1 k)
    (hα : α ∈ (smoothHermitianHodgeData hσ.compatible.metric (fun x v w => by
      convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
        exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M)
          x _).symm)).2.2.1 k) :
    letI : IsManifold 𝓘(ℝ, E) ∞ M :=
      (underlyingRealTangent (Module.finrank ℂ E) rfl M).property.1
    let ωg := (smoothKFormsToSmoothFormEquiv (E := E) M 2).symm
      (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ)
    (wedgeAlgebra 𝓘(ℝ, E) M).1 2 k ωg α ∈
      (smoothHermitianHodgeData hσ.compatible.metric (fun x v w => by
        convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
          exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M)
            x _).symm)).2.2.1 (2 + k) := by
  intro ωg
  let : IsManifold 𝓘(ℝ, E) ∞ M :=
    (underlyingRealTangent (Module.finrank ℂ E) rfl M).property.1
  let β := (wedgeAlgebra 𝓘(ℝ, E) M).1 2 k ωg α
  let e := smoothKFormsToSmoothFormEquiv (E := E) M
  change β ∈ _
  by_cases hβ : 2 + k ≤ 2 * Module.finrank ℂ E
  · let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    apply (mem_harmonicForms_iff_components _ _ hβ β).2
    apply (SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart
      (TauCeti.complexManifoldOrientation E M) (Nat.add_sub_of_le hβ) _).1
    change e (2 + k) ((wedgeAlgebra 𝓘(ℝ, E) M).1 2 k ωg α) ∈ _
    change toTauCetiSmoothForm 𝓘(ℝ, E) M (2 + k)
      ((wedgeAlgebra 𝓘(ℝ, E) M).1 2 k ωg α) ∈ _
    rw [kahlerLefschetzWedgeClosed_nativeWedge (I := 𝓘(ℝ, E)) (M := M) (a := ωg) (b := α)]
    change SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) (e 2 ((e 2).symm _)) (e k α) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact native_kahlerLefschetzWedge_mem_harmonic σ hσ k α hα hβ
  · have hdim : Module.finrank ℝ E < 2 + k := by
      rw [finrank_real_of_complex]
      exact Nat.lt_of_not_ge hβ
    have hz : e (2 + k) β = 0 := SmoothForm.eq_zero_of_finrank_lt hdim _
    have hzero : β = 0 := (e (2 + k)).injective (hz.trans (e (2 + k)).map_zero.symm)
    rw [hzero]
    exact Submodule.zero_mem _

end HodgeAtoms
