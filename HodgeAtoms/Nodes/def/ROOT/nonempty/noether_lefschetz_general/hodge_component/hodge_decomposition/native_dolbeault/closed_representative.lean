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
open Bundle TauCeti

namespace HodgeAtoms

/-- A Dolbeault-closed form on a compact Kähler manifold differs from a closed form of
the same type by a Dolbeault-exact form. -/
@[blueprint "kahler_dolbeault_closed_representative"]
theorem kahlerDolbeault_closedRepresentative
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    [T2Space M] [CompactSpace M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M)) (p q : ℕ)
    (α : Dolbeault.closedForms E M ℂ p q) :
    ∃ β : (SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) p q,
      β.val ∈ complexClosedForms 𝓘(ℝ, E) M (p + q) ∧
        β - α.val ∈ Dolbeault.exactForms E M ℂ p q := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  by_cases hk : p + q ≤ 2 * Module.finrank ℂ E
  · let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨hσ.compatible.metric.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun x : M => TangentSpace 𝓘(ℝ, E) x) := inferInstance
    let o := complexManifoldOrientation E M
    let l := 2 * Module.finrank ℂ E - (p + q)
    have hkl : p + q + l = 2 * Module.finrank ℂ E := Nat.add_sub_of_le hk
    obtain ⟨β, hβ, u, hu⟩ := kahlerPureHarmonic_split σ hσ p q l hkl α.val
    have hβClosed := SymplecticGeometry.complexHarmonicForms_le_complexClosedForms o hkl hβ
    have hβDolbeault : β ∈ Dolbeault.closedForms E M ℂ p q := by
      rw [Dolbeault.mem_closedForms, ((J.mem_typeForms p q _).mp β.property).delBar_eq,
        (mem_complexClosedForms 𝓘(ℝ, E) β.val).mp hβClosed, map_zero]
    refine ⟨β, hβClosed, (kahlerDolbeault_exact_iff_closed_laplacian_image
      σ hσ p q l hkl (β - α.val)).mpr ⟨sub_mem hβDolbeault α.property, -u, ?_⟩⟩
    change β.val - α.val.val = SmoothForm.complexHodgeLaplacian o hkl (-u.val)
    rw [hu, map_neg]
    abel
  · have hα : α.val.val = 0 := SmoothForm.eq_zero_of_finrank_lt
      (by rw [finrank_real_of_complex]; omega) α.val.val
    have hα' : α.val = 0 := Subtype.ext hα
    exact ⟨0, (complexClosedForms 𝓘(ℝ, E) M (p + q)).zero_mem,
      by rw [hα', sub_zero]; exact (Dolbeault.exactForms E M ℂ p q).zero_mem⟩

end HodgeAtoms
