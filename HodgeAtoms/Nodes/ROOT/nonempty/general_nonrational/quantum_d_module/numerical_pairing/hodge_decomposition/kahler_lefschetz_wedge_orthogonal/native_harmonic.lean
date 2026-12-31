module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_lefschetz_harmonic.native_complex
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData.api

@[expose] public section

open Bundle TauCeti
open scoped Manifold ContDiff RealInnerProductSpace TauCeti.ComplexManifold

namespace HodgeAtoms

universe u

/-- With the metric of a Kähler form `σ` and the complex orientation, native left wedge by the
complexification of `σ` carries a project harmonic form to the native complex harmonic
subspace. -/
@[blueprint "kahler_lefschetz_wedge_orthogonal.native_harmonic"]
theorem native_kahlerLefschetzWedge_mem_harmonic
    {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M)) (k : ℕ)
    (α : (smoothKForms (E := E) M).1 k)
    (hα : α ∈ (smoothHermitianHodgeData hσ.compatible.metric (fun x v w => by
      convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
        exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x _).symm)).2.2.1 k)
    (hk : 2 + k ≤ 2 * Module.finrank ℂ E) :
    letI : IsManifold 𝓘(ℝ, E) ∞ M :=
      (underlyingRealTangent (Module.finrank ℂ E) rfl M).property.1
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let C := smoothKFormsToSmoothFormEquiv (E := E) M
    SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ) (C k α) ∈
      SymplecticGeometry.complexHarmonicForms (complexManifoldOrientation E M)
        (Nat.add_sub_of_le hk) := by
  intro C
  let : IsManifold 𝓘(ℝ, E) ∞ M :=
    (underlyingRealTangent (Module.finrank ℂ E) rfl M).property.1
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.compatible.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let I := 𝓘(ℝ, E)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let o := complexManifoldOrientation E M
  let m := 2 * Module.finrank ℂ E
  have hkm : k ≤ m := by omega
  have hr : k + 2 ≤ m := by omega
  have hmetric (x : M) (v w : TangentSpace I x) : ⟪v, w⟫ = σ.eval₂ x v (J x w) :=
    hσ.compatible.metric_inner x v w
  have hJ : J.IsIntegrable := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold
  let a := C k α
  let b := SmoothForm.mapCoeff Complex.ofRealCLM σ
  have ha : a ∈ SymplecticGeometry.complexHarmonicForms o (Nat.add_sub_of_le hkm) :=
    (SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart o _ _).mpr
      ((mem_harmonicForms_iff_components _ _ hkm α).mp hα)
  have hright : SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) a b ∈
      SymplecticGeometry.complexHarmonicForms o (Nat.add_sub_of_le hr) :=
    nativeComplexLefschetz_mem_harmonic o hJ hσ.isClosed hmetric
      (Nat.add_sub_of_le hkm) (Nat.add_sub_of_le hr) a ha
  have hcast (d : ℕ) (hd : k + 2 = d) (hmd : d + (m - d) = m) :
      (LinearEquiv.cast (R := ℝ) (M := fun j ↦ SmoothForm I M ℂ j) hd)
        (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) a b) ∈
          SymplecticGeometry.complexHarmonicForms o hmd := by
    subst d
    exact hright
  have hswap :
      (LinearEquiv.cast (R := ℝ) (M := fun j ↦ SmoothForm I M ℂ j) (Nat.add_comm k 2))
        (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) a b) =
          SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) b a := by
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [SmoothForm.cast_apply]
    have hcomm : ∀ z w : ℂ,
        ContinuousLinearMap.mul ℝ ℂ z w = ContinuousLinearMap.mul ℝ ℂ w z := mul_comm
    have h := SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℂ) hcomm b a x v
    rw [Even.neg_one_pow (show Even (2 * k) from ⟨k, Nat.two_mul k⟩), one_smul] at h
    exact h.symm
  have hleft := hcast (2 + k) (Nat.add_comm k 2) (Nat.add_sub_of_le hk)
  rw [hswap] at hleft
  exact hleft

end HodgeAtoms
