module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_real_representative_harmonic_conj.primitive_form_real_representative_harmonic_conj_map_coeff
import SymplecticGeometry.Geometry.Manifold.DeRham.Hodge.Complex
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_real_representative_harmonic_conj.primitive_form_real_representative_harmonic_conj_native
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData.api

@[expose] public section
open CategoryTheory Bundle
open scoped Manifold ContDiff

/-- Pointwise conjugation preserves the complexified de Rham harmonic subspace for a
smooth Hermitian metric. -/
@[blueprint "primitive_form_real_representative_harmonic_conj"]
theorem primitive_form_real_representative_harmonic_conj
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]
    [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E
      (fun x : Y => TangentSpace 𝓘(ℝ, E) x))
    (hg : HodgeAtoms.isHermitianMetric (Module.finrank ℂ E) rfl Y g)
    (k : ℕ) (φ ψ : (HodgeAtoms.smoothKForms (E := E) Y).1 k)
    (hψ : ∀ (y : Y) (u : Fin k → TangentSpace 𝓘(ℝ, E) y),
      (ψ.1 y) u = starRingEnd ℂ ((φ.1 y) u))
    (hφ : φ ∈ (HodgeAtoms.smoothHermitianHodgeData g hg).2.2.1 k) :
    ψ ∈ (HodgeAtoms.smoothHermitianHodgeData g hg).2.2.1 k := by
  let H := (HodgeAtoms.smoothHermitianHodgeData g hg).2.2.1 k
  by_cases hk : k ≤ 2 * Module.finrank ℂ E
  · letI : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, E) y) :=
      ⟨g.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E
        (fun y : Y => TangentSpace 𝓘(ℝ, E) y) := inferInstance
    let o := TauCeti.complexManifoldOrientation E Y
    let hkl := Nat.add_sub_of_le hk
    have harm (a : TauCeti.SmoothForm 𝓘(ℝ, E) Y ℂ k) :
        a ∈ H ↔ a ∈ SymplecticGeometry.complexHarmonicForms o hkl :=
      (HodgeAtoms.mem_harmonicForms_iff_components g hg hk a).trans
        (SymplecticGeometry.mem_complexHarmonicForms_iff_realPart_imaginaryPart o hkl _).symm
    have hn := (harm φ).1 hφ
    apply (harm ψ).2
    have he : ψ = TauCeti.SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ :=
      HodgeAtoms.primitiveHarmonicConj_mapCoeff_smooth Y k φ ψ hψ
    rw [he]
    exact HodgeAtoms.primitiveHarmonicConj_native o hkl hn
  · have hdim : Module.finrank ℝ E < k := by
      rw [finrank_real_of_complex]
      exact Nat.lt_of_not_ge hk
    have hψ0 : ψ = 0 := TauCeti.SmoothForm.eq_zero_of_finrank_lt hdim _
    change ψ ∈ H
    rw [hψ0]
    exact H.zero_mem
