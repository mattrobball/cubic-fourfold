module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import HodgeAtoms.Nodes.def.thom_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.cpn_universal_case
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.smooth_projective_classification
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective

@[expose] public section

open Bundle CategoryTheory TauCeti Module AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The smooth exponential boundary class of a complex line bundle maps, under the
canonical comparison with singular cohomology, to minus the Tau Ceti Euler class of its complex-oriented
underlying real bundle. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class"]
theorem smoothExponentialBoundaryIsEulerClass
    (dMC dNC dMR dNR : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin dMC → ℂ) M] [IsManifold 𝓘(ℂ, Fin dMC → ℂ) ω M]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [CompactSpace M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [∀ x, FiniteDimensional ℝ (E x)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    let cmp := (AddEquiv.ofBijective
      (singularToConstantSheafCohomology dMC M 2)
      (singularToConstantSheafCohomology_bijective dMC M 2)).symm
    let euler := TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      ℂ E (finrank ℝ ℂ)
    ∀ (o : OrientedRealVectorBundle M ℂ E (Fin (finrank ℝ ℂ)))
      (ho : ∀ (x : M) (e : E x ≃ₗ[ℂ] ℂ),
        Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ) (o.toVectorBundleOrientation x) =
          Complex.basisOneI.orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm))
      (u : (thomPair ℂ E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)) (hu : HodgeAtoms.IsOrientedThomClass o u),
      let eulerSing : (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
          (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ) := euler.hom u
      cmp ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
        (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2) =
        -cast (by rw [Complex.finrank_real_complex])
          ((cochainModelComparison ℤ (TopCat.of M) (finrank ℝ ℂ)).inv eulerSing) := by
  obtain ⟨n, hn, d, instCS, _, K, _, _, _, _, _, _, _, _, _, hlineK, ⟨ψ, hψ, hψ'⟩,
    f, hf, φ, hφ⟩ := smoothProjectiveClassification dMR M E hline
  exact classifyingTransfer dMC n dMR d M (Projectivization ℂ (Fin (n + 1) → ℂ)) E hline K hlineK
    f hf φ hφ (cpnUniversalCase n hn d instCS K hlineK ψ hψ hψ')

end HodgeAtoms
