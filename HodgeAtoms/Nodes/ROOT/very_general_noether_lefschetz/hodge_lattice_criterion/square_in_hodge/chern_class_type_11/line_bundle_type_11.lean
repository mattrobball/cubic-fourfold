module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_forms
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.class_mem_hodge
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.integer_to_complex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class

@[expose] public section

open CategoryTheory
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The image in `H²(Y; ℂ)` of the integral first Chern class of a holomorphic line bundle on a
Hausdorff second-countable complex manifold lies in the Hodge component `H^{1,1}(Y)`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.line_bundle_type_11"]
theorem lineBundle_chernClass_mem_hodge11 {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y] {ι : Type} (Z : VectorBundleCore ℂ Y ℂ ι)
    (hZ : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω) :
    letI := hZ
    letI : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (Fin n → ℂ) Y
    ((integerToComplexCohomology (TopCat.of Y) 2).hom
        ((cochainModelComparison ℤ (TopCat.of Y) 2).hom (integralFirstChernClass n Y Z.Fiber)) :
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (1 + 1)).obj
        (Opposite.op (TopCat.of Y))) ∈
      (deRhamClass (E := Fin n → ℂ) Y).2 1 1 := by
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (Fin n → ℂ) Y
  obtain ⟨Ω, η, θ, hηΩ, hθ, hd, hlog⟩ := exists_chernConnectionForms Y Z hZ
  obtain ⟨u, hu, h⟩ := deRhamClass_eq_of_connectionForms Y Z hZ Ω θ hθ hd hlog
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hu0 : u ≠ 0 := by
    rcases hu with rfl | rfl
    · exact hne
    · exact neg_ne_zero.mpr hne
  exact mem_hodge_of_deRhamClass_eq_smul (E := Fin n → ℂ) Y 1 1 Ω η hηΩ _ u hu0 h

end HodgeAtoms
