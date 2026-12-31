module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault.laplacian_range
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.native_dolbeault.pure_harmonic_split

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open Bundle SymplecticGeometry TauCeti

namespace HodgeAtoms

/-- De Rham exactness and Dolbeault exactness agree on closed pure-type forms on a compact
Kähler manifold. -/
@[blueprint "kahler_dolbeault_exact_iff"]
theorem kahlerDolbeault_exact_iff
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [T2Space M] [CompactSpace M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p q : ℕ)
    (α : (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) p q)
    (hα : α.val ∈ complexClosedForms 𝓘(ℝ, E) M (p + q)) :
    α.val ∈ complexExactForms 𝓘(ℝ, E) M (p + q) ↔
      α ∈ Dolbeault.exactForms E M ℂ p q := by
  by_cases hdim : p + q ≤ 2 * Module.finrank ℂ E
  · let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let o := complexManifoldOrientation E M
    let J := SmoothAlmostComplexStructure.ofComplexManifold E M
    let l := 2 * Module.finrank ℂ E - (p + q)
    have hkl : p + q + l = 2 * Module.finrank ℂ E := by dsimp [l]; omega
    have hDolClosed : α ∈ Dolbeault.closedForms E M ℂ p q := by
      rw [Dolbeault.mem_closedForms]
      rw [((J.mem_typeForms p q _).mp α.property).delBar_eq,
        (mem_complexClosedForms 𝓘(ℝ, E) α.val).mp hα, map_zero]
    have hRange := kahlerDolbeault_exact_iff_closed_laplacian_image σ hσ p q l hkl α
    dsimp only at hRange
    rw [hRange]
    constructor
    · intro hExact
      refine ⟨hDolClosed, ?_⟩
      obtain ⟨h, hh, u, hsplit⟩ := kahlerPureHarmonic_split σ hσ p q l hkl α
      have hΔclosed : SmoothForm.complexHodgeLaplacian o hkl u.val ∈
          complexClosedForms 𝓘(ℝ, E) M (p + q) := by
        have hsub : SmoothForm.complexHodgeLaplacian o hkl u.val = α.val - h.val :=
          eq_sub_of_add_eq' hsplit.symm
        rw [hsub]
        exact sub_mem hα (complexHarmonicForms_le_complexClosedForms o hkl hh)
      have hΔexact : SmoothForm.complexHodgeLaplacian o hkl u.val ∈
          complexExactForms 𝓘(ℝ, E) M (p + q) :=
        mem_complexExactForms_of_complexHodgeLaplacian_mem_complexClosedForms o hkl hΔclosed
      have hhExact : h.val ∈ complexExactForms 𝓘(ℝ, E) M (p + q) := by
        have hsub : h.val = α.val - SmoothForm.complexHodgeLaplacian o hkl u.val :=
          eq_sub_of_add_eq hsplit.symm
        rw [hsub]
        exact sub_mem hExact hΔexact
      let w : complexHarmonicForms o hkl := ⟨h.val, hh⟩
      have hw : complexHarmonicForms.toComplexDeRhamCohomology o hkl w = 0 := by
        rw [complexHarmonicForms.toComplexDeRhamCohomology_apply]
        exact (complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) (p + q) _).mpr hhExact
      have hwZero : w = 0 :=
        (complexHarmonicForms.toComplexDeRhamCohomology_bijective o hkl).injective
          (by rw [hw, map_zero])
      have hhZero : h.val = 0 := congrArg Subtype.val hwZero
      exact ⟨u, by rw [hsplit, hhZero, zero_add]⟩
    · rintro ⟨_, u, hu⟩
      rw [hu] at hα ⊢
      exact mem_complexExactForms_of_complexHodgeLaplacian_mem_complexClosedForms o hkl hα
  · have hα0 : α.val = 0 :=
      SmoothForm.eq_zero_of_finrank_lt (by rw [finrank_real_of_complex]; omega) α.val
    have hαsub : α = 0 := Subtype.ext hα0
    rw [hα0, hαsub]
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩

end HodgeAtoms
