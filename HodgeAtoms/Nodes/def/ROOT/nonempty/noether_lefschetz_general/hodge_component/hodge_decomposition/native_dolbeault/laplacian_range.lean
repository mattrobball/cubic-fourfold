module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault.laplacian_exterior_derivative
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault.projected_laplacian_zero
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault.projected_laplacian_succ
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault.pure_harmonic_split

public section

open Bundle SymplecticGeometry TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Dolbeault exact forms are the Dolbeault-closed forms in the pure Laplacian image. -/
@[blueprint "kahler_dolbeault_exact_iff_closed_laplacian_image"]
theorem kahlerDolbeault_exact_iff_closed_laplacian_image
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
    α ∈ Dolbeault.exactForms E M ℂ p q ↔
      α ∈ Dolbeault.closedForms E M ℂ p q ∧
        ∃ u : (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) p q,
          α.val = SmoothForm.complexHodgeLaplacian o hkl u.val := by
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.compatible.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
      (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
  let o := complexManifoldOrientation E M
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hJ : J.IsIntegrable := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold
  have hg (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
      inner ℝ v w = σ.eval₂ x v (J x w) := hσ.compatible.metric_inner x v w
  have commute (r s : ℕ) (hcur : p + r + (s + 1) = 2 * Module.finrank ℂ E)
      (hnext : p + (r + 1) + s = 2 * Module.finrank ℂ E)
      (u : J.typeForms (F := ℂ) p r) :
      J.delBar (SmoothForm.complexHodgeLaplacian o hcur u.val) =
        SmoothForm.complexHodgeLaplacian o hnext (J.delBar u.val) := by
    have hu := (J.mem_typeForms p r _).mp u.property
    have hΔu := hu.complexHodgeLaplacian o hJ hσ.isClosed hg hcur
    rw [hΔu.delBar_eq, hu.delBar_eq,
      ← J.typeProjection_complexHodgeLaplacian o hJ hσ.isClosed hg hnext]
    exact congrArg (J.typeProjection p (r + 1))
      (by simpa only [complexMextDerivₗ_apply] using
        complexHodgeLaplacian_exteriorDerivative o hcur hnext u.val)
  have derivative_range (r s : ℕ)
      (hcur : p + r + (s + 1) = 2 * Module.finrank ℂ E)
      (hnext : p + (r + 1) + s = 2 * Module.finrank ℂ E)
      (φ : J.typeForms (F := ℂ) p r) :
      ∃ u : J.typeForms (F := ℂ) p (r + 1),
        J.delBar φ.val = SmoothForm.complexHodgeLaplacian o hnext u.val := by
    obtain ⟨h, hh, u, hφ⟩ := kahlerPureHarmonic_split σ hσ p r (s + 1) hcur φ
    have hzero : J.delBar h.val = 0 := by
      rw [((J.mem_typeForms p r _).mp h.property).delBar_eq,
        (mem_complexClosedForms 𝓘(ℝ, E) h.val).mp
          (complexHarmonicForms_le_complexClosedForms o hcur hh), map_zero]
    refine ⟨J.delBarType p r u, ?_⟩
    rw [J.coe_delBarType, ← commute r s hcur hnext u, hφ, map_add, hzero, zero_add]
  constructor
  · intro hα
    refine ⟨Dolbeault.exactForms_le_closedForms p q hα, ?_⟩
    cases q with
    | zero =>
      rw [Dolbeault.exactForms_zero, Submodule.mem_bot] at hα
      subst α
      exact ⟨0, by simp⟩
    | succ q =>
      obtain ⟨φ, hφ⟩ := (Dolbeault.mem_exactForms_succ p q α).mp hα
      obtain ⟨u, hu⟩ := derivative_range q l (by omega) hkl φ
      exact ⟨u, hφ.symm.trans hu⟩
  · rintro ⟨hα, u, hu⟩
    have hbarα := (Dolbeault.mem_closedForms p q α).mp hα
    have hbarU : J.delBar u.val = 0 := by
      cases l with
      | zero =>
        exact SmoothForm.eq_zero_of_finrank_lt
          (by rw [finrank_real_of_complex]; omega) _
      | succ l =>
        have hnext : p + (q + 1) + l = 2 * Module.finrank ℂ E := by omega
        have hh : J.delBar u.val ∈ complexHarmonicForms o hnext := by
          rw [mem_complexHarmonicForms_iff, ← commute q l hkl hnext u, ← hu, hbarα]
        obtain ⟨v, hv⟩ := derivative_range q l hkl hnext u
        have hvClosed := complexHarmonicForms_le_complexClosedForms o hnext hh
        have hvExact : J.delBar u.val ∈ complexExactForms 𝓘(ℝ, E) M (p + (q + 1)) := by
          rw [hv] at hvClosed ⊢
          exact mem_complexExactForms_of_complexHodgeLaplacian_mem_complexClosedForms o hnext
            hvClosed
        let w : complexHarmonicForms o hnext := ⟨J.delBar u.val, hh⟩
        have hw : complexHarmonicForms.toComplexDeRhamCohomology o hnext w = 0 := by
          rw [complexHarmonicForms.toComplexDeRhamCohomology_apply]
          exact (complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) (p + (q + 1)) _).mpr hvExact
        have hwZero : w = 0 := (complexHarmonicForms.toComplexDeRhamCohomology_bijective
          o hnext).injective (by rw [hw, map_zero])
        exact congrArg Subtype.val hwZero
    let uClosed : Dolbeault.closedForms E M ℂ p q :=
      ⟨u, (Dolbeault.mem_closedForms p q u).mpr hbarU⟩
    cases q with
    | zero =>
      rw [Dolbeault.exactForms_zero, Submodule.mem_bot]
      let P (g : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)) : Prop :=
        letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := g
        ∀ hg : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
          (fun x : M => TangentSpace 𝓘(ℝ, E) x),
          letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
            (fun x : M => TangentSpace 𝓘(ℝ, E) x) := hg
          let o := complexManifoldOrientation E M
          SmoothForm.complexHodgeLaplacian o hkl uClosed.val.val = 0
      have hNamed : P hσ.compatible.riemannianBundle := by
        intro hg
        letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
          hσ.compatible.riemannianBundle
        letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
            (fun x : M => TangentSpace 𝓘(ℝ, E) x) := hg
        exact kahlerProjectedLaplacian_closedZero σ hσ p l hkl uClosed
      have hInline : P ⟨hσ.compatible.metric.toRiemannianMetric⟩ :=
        (congrArg P hσ.compatible.riemannianBundle_def).mp hNamed
      have hzero := hInline inferInstance
      have hzero_u : SmoothForm.complexHodgeLaplacian o hkl u.val = 0 := by
        simpa [o, uClosed] using hzero
      exact Subtype.ext (hu.trans hzero_u)
    | succ q =>
      let z := J.typeProjection p q
        (SmoothForm.complexifyₗ (SmoothForm.codifferential o hkl) u.val)
      have hz : z ∈ J.typeForms (F := ℂ) p q :=
        (J.mem_typeForms p q _).mpr (J.isOfType_typeProjection rfl _)
      refine (Dolbeault.mem_exactForms_succ p q α).mpr ⟨(2 : ℂ) • ⟨z, hz⟩, ?_⟩
      change J.delBar ((2 : ℂ) • z) = α.val
      rw [map_smul]
      let P (g : RiemannianBundle
          (fun x : M => TangentSpace 𝓘(ℝ, E) x)) : Prop :=
        letI := g
        ∀ hg : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
            (fun x : M => TangentSpace 𝓘(ℝ, E) x),
          letI := hg
          SmoothForm.complexHodgeLaplacian o hkl uClosed.val.val =
            (2 : ℂ) • J.delBar (J.typeProjection p q
              (SmoothForm.complexifyₗ (SmoothForm.codifferential o hkl) uClosed.val.val))
      have hNamed : P hσ.compatible.riemannianBundle := by
        intro hg
        exact kahlerProjectedLaplacian_closedSucc σ hσ p q l hkl uClosed
      have hInline :
          P ⟨hσ.compatible.metric.toRiemannianMetric⟩ :=
        (congrArg P hσ.compatible.riemannianBundle_def).mp hNamed
      exact (hu.trans (hInline inferInstance)).symm

end HodgeAtoms
