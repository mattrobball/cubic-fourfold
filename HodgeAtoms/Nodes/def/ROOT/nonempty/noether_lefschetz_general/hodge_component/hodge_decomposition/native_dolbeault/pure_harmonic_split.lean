module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.Kahler

public section

open Bundle SymplecticGeometry TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Project the native harmonic splitting to a single bidegree. -/
@[blueprint "kahler_pure_harmonic_split"]
theorem kahlerPureHarmonic_split
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [T2Space M] [CompactSpace M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p q l : ℕ)
    (hkl : p + q + l = 2 * Module.finrank ℂ E)
    (α : (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) p q) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let o := complexManifoldOrientation E M
    let T := (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) p q
    ∃ h : T, h.val ∈ complexHarmonicForms o hkl ∧
      ∃ u : T, α.val = h.val + SmoothForm.complexHodgeLaplacian o hkl u.val := by
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.compatible.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let o := complexManifoldOrientation E M
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hJ : J.IsIntegrable := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold
  have hg (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
      inner ℝ v w = σ.eval₂ x v (J x w) := hσ.compatible.metric_inner x v w
  obtain ⟨h, hh, u, hsplit⟩ :=
    exists_mem_complexHarmonicForms_add_complexHodgeLaplacian o hkl α.val
  have hα : J.typeProjection p q α.val = α.val :=
    ((J.mem_typeForms p q _).mp α.property).typeProjection_self
  have hpure (φ : SmoothForm 𝓘(ℝ, E) M ℂ (p + q)) :
      J.typeProjection p q φ ∈ J.typeForms (F := ℂ) p q :=
    (J.mem_typeForms p q _).mpr (J.isOfType_typeProjection rfl φ)
  refine ⟨⟨_, hpure h⟩, J.typeProjection_mem_complexHarmonicForms o hJ hσ.isClosed hg hkl p q hh,
    ⟨_, hpure u⟩, ?_⟩
  change α.val = J.typeProjection p q h +
    SmoothForm.complexHodgeLaplacian o hkl (J.typeProjection p q u)
  rw [← hα, hsplit, map_add, J.typeProjection_complexHodgeLaplacian o hJ hσ.isClosed hg]

end HodgeAtoms
