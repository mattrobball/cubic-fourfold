module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.exponential_cocycle
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham

@[expose] public section

open CategoryTheory
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Čech-de Rham comparison for the exponential sequence. Let `Ω` be a closed smooth complex
`2`-form on a complex manifold with smooth local `1`-forms `θ_j` on the trivializing opens of a
holomorphic line bundle `L`, with `dθ_j = Ω` and `θ_j - θ_k = dlog g_jk`. Then the de Rham class of
`Ω` is `2πi` or `-2πi` times the image of `c_1(L)` in `H²(Y; ℂ)`; the sign depends on the
conventions for the connecting map and is not fixed here. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class"]
theorem deRhamClass_eq_of_connectionForms {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y] {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω)
    (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
    (θ : ι → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1)
    (_hθ : ∀ j, ∀ y ∈ Z.baseSet j,
      ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
        (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (θ j x)) y)
    (_hd : ∀ j, ∀ y ∈ Z.baseSet j, TauCeti.mextDeriv (θ j) y = Ω.1.1 y)
    (_hlog : ∀ j k, ∀ y ∈ Z.baseSet j ∩ Z.baseSet k,
      θ j y - θ k y =
        TauCeti.mlogDeriv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ Z.coordChange j k x (1 : ℂ)) y) :
    letI : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (Fin n → ℂ) Y
    letI := hZ
    ∃ u : ℂ, (u = 2 * Real.pi * Complex.I ∨ u = -(2 * Real.pi * Complex.I)) ∧
      (deRhamClass (E := Fin n → ℂ) Y).1 (1 + 1) Ω =
        u • ((integerToComplexCohomology (TopCat.of Y) 2).hom
          ((cochainModelComparison ℤ (TopCat.of Y) 2).hom
            (integralFirstChernClass n Y Z.Fiber)) :
          (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (1 + 1)).obj
            (Opposite.op (TopCat.of Y))) := by
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (Fin n → ℂ) Y
  let _ := hZ
  obtain ⟨κ, U, r, hU, hr, f, z, hf, hz, hc⟩ := connectionExponentialCocycle Y Z hZ
  have hdf : ∀ j k, ∀ y ∈ U j ⊓ U k,
      θ (r j) y - θ (r k) y =
        TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (f j k)) y := by
    intro j k y hy
    rw [_hlog (r j) (r k) y ⟨hr j hy.1, hr k hy.2⟩]
    apply TauCeti.mlogDeriv_eq_of_eventuallyEq_mul_exp one_ne_zero
      ((hf j k y hy).1.mdifferentiableAt (by simp))
    filter_upwards [(U j ⊓ U k).isOpen.mem_nhds hy] with x hx
    simpa only [one_mul] using (hf j k x hx).2.symm
  exact deRhamClass_eq_of_cechPrimitives Y U hU Ω (θ ∘ r)
    (fun j y hy ↦ _hθ (r j) y (hr j hy)) (fun j y hy ↦ _hd (r j) y (hr j hy))
    f (fun j k y hy ↦ (hf j k y hy).1) hdf (integralFirstChernClass n Y Z.Fiber) z hz hc

end HodgeAtoms
