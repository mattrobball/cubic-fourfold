module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.LogDeriv
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_forms.metric_potentials
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_forms.local_connection
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_forms.local_curvature_type
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_forms.glue_curvature
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.closed_forms_of_type_pq
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A holomorphic line bundle on a Hausdorff second-countable complex manifold has a closed smooth
`(1,1)`-form `Ω` and smooth local `1`-forms `θ_j` on the trivializing opens with `dθ_j = Ω` and
`θ_j - θ_k = dlog g_jk`, where `g_jk` is the transition function from `j` to `k`. (Take a Hermitian
metric with local weights `φ_j`, and `θ_j = ∂φ_j`.) -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_forms"]
theorem exists_chernConnectionForms {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y] {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (_hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω) :
    ∃ (Ω : (closedForms (Fin n → ℂ) Y).1 (1 + 1))
      (η : closedFormsOfTypePQ (E := Fin n → ℂ) Y 1 1)
      (θ : ι → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1),
      η.1.1 = Ω.1 ∧
      (∀ j, ∀ y ∈ Z.baseSet j,
        ContMDiffAt 𝓘(ℝ, Fin n → ℂ) (𝓘(ℝ, Fin n → ℂ).prod 𝓘(ℝ, (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ)) ∞
          (fun x ↦ Bundle.TotalSpace.mk' ((Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) x (θ j x)) y) ∧
      (∀ j, ∀ y ∈ Z.baseSet j, TauCeti.mextDeriv (θ j) y = Ω.1.1 y) ∧
      (∀ j k, ∀ y ∈ Z.baseSet j ∩ Z.baseSet k,
        θ j y - θ k y =
          TauCeti.mlogDeriv 𝓘(ℝ, Fin n → ℂ) (fun x ↦ Z.coordChange j k x (1 : ℂ)) y) := by
  obtain ⟨φ, hφ, hchange⟩ := exists_chernMetricPotentials (n := n) Y Z _hZ
  let θ : ι → TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1 := fun j y ↦
    ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y).toEndomorphism y).typeProjection 1 0
      (TauCeti.mextDeriv
        (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ j x : ℂ))) y)
  obtain ⟨hθsmooth, hθchange, hθagree⟩ := chernLocalConnection (n := n) Y Z _hZ φ hφ hchange
  have hθtype (j : ι) (y : Y) (hy : y ∈ Z.baseSet j) :
      (TauCeti.mextDeriv (θ j) y).IsOfType
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y).toEndomorphism y) 1 1 :=
    mextDeriv_delPotential_isOfType_one_one (n := n) Y (Z.isOpen_baseSet j) (φ j) (hφ j) y hy
  obtain ⟨Ω, η, hη, hΩ⟩ :=
    exists_closedOneOne_of_local_exteriorDerivatives (n := n) Y Z.baseSet Z.isOpen_baseSet
      (fun y ↦ ⟨Z.indexAt y, Z.mem_baseSet_at y⟩) θ hθsmooth hθagree hθtype
  exact ⟨Ω, η, θ, hη, hθsmooth, hΩ, hθchange⟩

end HodgeAtoms
