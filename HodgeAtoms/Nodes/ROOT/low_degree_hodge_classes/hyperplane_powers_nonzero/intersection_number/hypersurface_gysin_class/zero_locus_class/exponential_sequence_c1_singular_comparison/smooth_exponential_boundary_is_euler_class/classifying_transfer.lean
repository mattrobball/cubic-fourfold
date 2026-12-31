module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import HodgeAtoms.Nodes.def.thom_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_boundary_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_complex_oriented_thom_data
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer_euler_comparison_naturality
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Topology.VectorBundle.EulerClass
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison_public.singularToConstantSheafCohomology_bijective
public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Separation.GDelta

@[expose] public section

open Bundle CategoryTheory TauCeti Module AlgebraicTopology.Singular
open HodgeAtoms.SheafSingular
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- Transfer of the identity "smooth exponential boundary class = negative Tau Ceti Euler class" along a smooth
classifying map: if it holds for a smooth complex line bundle `K` on `N`, and `E` on `M` is
smoothly isomorphic to the pullback of `K` along a smooth map `f : M → N` (a fibrewise
complex-linear isomorphism `φ x : E x ≃ K (f x)` whose total-space map is smooth), then it holds
for `E`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.classifying_transfer"]
theorem classifyingTransfer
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
    (hφ : ContMDiff (𝓘(ℝ, Fin dMR → ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, Fin dNR → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : TotalSpace ℂ E => (⟨f z.1, φ z.1 z.2⟩ : TotalSpace ℂ K)))
    (hK :
      let cmp := (AddEquiv.ofBijective
        (singularToConstantSheafCohomology dNC N 2)
        (singularToConstantSheafCohomology_bijective dNC N 2)).symm
      let euler := TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        ℂ K (finrank ℝ ℂ)
      ∀ (o : OrientedRealVectorBundle N ℂ K (Fin (finrank ℝ ℂ)))
        (ho : ∀ (y : N) (e : K y ≃ₗ[ℂ] ℂ),
          Orientation.map (Fin (finrank ℝ ℂ)) (e.restrictScalars ℝ) (o.toVectorBundleOrientation y) =
            Complex.basisOneI.orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm))
        (u : (thomPair ℂ K).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
          (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ)) (hu : HodgeAtoms.IsOrientedThomClass o u),
        let eulerSing : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
            (ModuleCat.of ℤ ℤ) (finrank ℝ ℂ) := euler.hom u
        cmp ((smoothExponentialSequenceAndTransitionClass dNR N K hlineK).1.2.1
          (smoothExponentialSequenceAndTransitionClass dNR N K hlineK).1.2.2) =
          -cast (by rw [Complex.finrank_real_complex])
            ((cochainModelComparison ℤ (TopCat.of N) (finrank ℝ ℂ)).inv eulerSing)) :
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
  intro cmp euler o ho u hu
  let fSmooth : ContMDiffMap 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, Fin dNR → ℝ) M N ∞ := ⟨f, hf⟩
  letI : ∀ x, Module ℝ ((fSmooth *ᵖ K) x) := fun x =>
    Module.complexToReal ((fSmooth *ᵖ K) x)
  letI : VectorBundle ℝ ℂ (fSmooth *ᵖ K) := VectorBundle.pullback ℝ fSmooth
  letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ K) 𝓘(ℝ, Fin dMR → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ K 𝓘(ℝ, Fin dMR → ℝ) fSmooth
  obtain ⟨oK, hoK, uK, huK⟩ :=
    HodgeAtoms.classifyingTransfer_complexOrientedThomData dNR N K hlineK
  have hK' := hK oK hoK uK huK
  have hBoundary := HodgeAtoms.classifyingTransfer_boundary_naturality
    dMC dNC dMR dNR M N E hline K hlineK f hf φ hφ
  have hEuler := HodgeAtoms.classifyingTransfer_euler_comparison_naturality
    dMC dNC dMR dNR M N E hline K hlineK f hf φ hφ oK hoK uK huK o ho u hu
  calc
    _ = cohomologyMap ℤ 2 (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))
        ((AddEquiv.ofBijective (singularToConstantSheafCohomology dNC N 2)
          (singularToConstantSheafCohomology_bijective dNC N 2)).symm
          ((smoothExponentialSequenceAndTransitionClass dNR N K hlineK).1.2.1
            (smoothExponentialSequenceAndTransitionClass dNR N K hlineK).1.2.2)) := by
      exact hBoundary.symm
    _ = cohomologyMap ℤ 2 (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))
        (-cast (by rw [Complex.finrank_real_complex])
          ((cochainModelComparison ℤ (TopCat.of N) (finrank ℝ ℂ)).inv
            ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
              ℂ K (finrank ℝ ℂ)).hom uK))) := by
      rw [hK']
    _ = -cast (by rw [Complex.finrank_real_complex])
        ((cochainModelComparison ℤ (TopCat.of M) (finrank ℝ ℂ)).inv
          ((TauCeti.eulerClass (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
            ℂ E (finrank ℝ ℂ)).hom u)) := by
      rw [map_neg, hEuler]

end HodgeAtoms
