module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.VectorBundle.EulerClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.smooth_boundary_pullback_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.pullback_lift_smooth
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality.transition_class_invariance
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas

public section

open Bundle CategoryTheory TauCeti Module AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The smooth exponential boundary class in singular cohomology is natural under a smooth
fiberwise complex-linear isomorphism from a line bundle to the pullback of another line bundle. -/
@[blueprint "HodgeAtoms.classifyingTransfer_boundary_naturality"]
theorem classifyingTransfer_boundary_naturality
    (dMC dNC dMR dNR : ℕ) (M N : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Fin dMC → ℂ) M] [IsManifold 𝓘(ℂ, Fin dMC → ℂ) ω M]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [CompactSpace M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (Fin dNC → ℂ) N] [IsManifold 𝓘(ℂ, Fin dNC → ℂ) ω N]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    [CompactSpace N]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [∀ x, FiniteDimensional ℝ (E x)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (K : N → Type) [∀ y, AddCommGroup (K y)] [∀ y, Module ℂ (K y)]
    [∀ y, TopologicalSpace (K y)] [TopologicalSpace (TotalSpace ℂ K)]
    [∀ y, FiniteDimensional ℝ (K y)] [FiberBundle ℂ K]
    [VectorBundle ℂ ℂ K] [VectorBundle ℝ ℂ K]
    [ContMDiffVectorBundle ∞ ℂ K 𝓘(ℝ, Fin dNR → ℝ)]
    (hlineK : ∀ y, Module.finrank ℂ (K y) = 1)
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, Fin dNR → ℝ) ∞ f)
    (φ : ∀ x, E x ≃ₗ[ℂ] K (f x))
    (hφ : ContMDiff (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin dNR → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : TotalSpace ℂ E => (⟨f z.1, φ z.1 z.2⟩ : TotalSpace ℂ K))) :
    let cmpM := (AddEquiv.ofBijective
      (singularToConstantSheafCohomology dMC M 2)
      (singularToConstantSheafCohomology_bijective dMC M 2)).symm
    let cmpN := (AddEquiv.ofBijective
      (singularToConstantSheafCohomology dNC N 2)
      (singularToConstantSheafCohomology_bijective dNC N 2)).symm
    let cM := cmpM ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
      (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2)
    let cN := cmpN ((smoothExponentialSequenceAndTransitionClass dNR N K hlineK).1.2.1
      (smoothExponentialSequenceAndTransitionClass dNR N K hlineK).1.2.2)
    cohomologyMap ℤ 2 (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))) cN = cM := by
  let fSmooth : ContMDiffMap 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, Fin dNR → ℝ) M N ∞ := ⟨f, hf⟩
  letI : ∀ y, Module ℝ ((fSmooth *ᵖ K) y) := fun y =>
    Module.complexToReal ((fSmooth *ᵖ K) y)
  letI : VectorBundle ℝ ℂ (fSmooth *ᵖ K) := VectorBundle.pullback ℝ fSmooth
  letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ K) 𝓘(ℝ, Fin dMR → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ K 𝓘(ℝ, Fin dMR → ℝ) fSmooth
  have hlineP : ∀ x, Module.finrank ℂ ((fSmooth *ᵖ K) x) = 1 := fun x => hlineK (f x)
  have hφ' := classifyingTransferBoundaryNaturalityPullbackLiftSmooth
    dMR dNR M N E K fSmooth φ hφ
  have htransEq : smoothLineBundleTransitionClass 𝓘(ℝ, Fin dMR → ℝ) M ℂ
        (fSmooth *ᵖ K) hlineP =
      smoothLineBundleTransitionClass 𝓘(ℝ, Fin dMR → ℝ) M ℂ E hline :=
    (classifyingTransferBoundaryNaturalityTransitionClassInvariance dMR M E hline
      (fSmooth *ᵖ K) hlineP φ hφ').symm
  obtain ⟨hzP, hSEP, -, -, -, hδP, htrP, -⟩ :=
    (smoothExponentialSequenceAndTransitionClass dMR M (fSmooth *ᵖ K) hlineP).2
  obtain ⟨hzE, hSEE, -, -, -, hδE, htrE, -⟩ :=
    (smoothExponentialSequenceAndTransitionClass dMR M E hline).2
  have hδeq : (smoothExponentialSequenceAndTransitionClass dMR M
        (fSmooth *ᵖ K) hlineP).1.2.1
        (smoothExponentialSequenceAndTransitionClass dMR M (fSmooth *ᵖ K) hlineP).1.2.2 =
      (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
        (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2 := by
    rw [hδP, htrP, hδE, htrE, htransEq]
  let δP := (smoothExponentialSequenceAndTransitionClass dMR M
      (fSmooth *ᵖ K) hlineP).1.2.1
    (smoothExponentialSequenceAndTransitionClass dMR M (fSmooth *ᵖ K) hlineP).1.2.2
  let δE := (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
    (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2
  let δK := (smoothExponentialSequenceAndTransitionClass dNR N K hlineK).1.2.1
    (smoothExponentialSequenceAndTransitionClass dNR N K hlineK).1.2.2
  let cmpM := (AddEquiv.ofBijective (singularToConstantSheafCohomology dMC M 2)
    (singularToConstantSheafCohomology_bijective dMC M 2)).symm
  let cmpN := (AddEquiv.ofBijective (singularToConstantSheafCohomology dNC N 2)
    (singularToConstantSheafCohomology_bijective dNC N 2)).symm
  have hcmp : cmpM δP = cmpM δE := congrArg cmpM hδeq
  have hpb := smoothBoundaryPullbackNaturality dNC dMC dNR dMR N M f hf K hlineK
  show cohomologyMap ℤ 2 (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))) (cmpN δK) =
    cmpM δE
  exact hpb.trans hcmp

end HodgeAtoms
