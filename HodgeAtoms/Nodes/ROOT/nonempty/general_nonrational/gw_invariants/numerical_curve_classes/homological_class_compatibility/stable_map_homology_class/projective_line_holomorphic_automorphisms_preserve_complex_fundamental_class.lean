module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

@[blueprint "chartLocalClass_homeomorph"]
theorem chartLocalClass_homeomorph (N : ℕ)
    {M M' : Type} [TopologicalSpace M] [T1Space M] [TopologicalSpace M'] [T1Space M']
    (h : M ≃ₜ M') (φ : OpenPartialHomeomorph M' (Fin N → ℂ))
    (x : M) (hx : h x ∈ φ.source) :
    relativeHomologyMap ℤ (2 * N)
      (TopPair.ofSubsetHom (A := ({x}ᶜ : Set M)) (B := ({h x}ᶜ : Set M')) (TopCat.ofHom h.toContinuousMap)
        (fun _ hy he => hy (h.injective he)))
      (chartLocalClass N (h.transOpenPartialHomeomorph φ) x hx) =
        chartLocalClass N φ (h x) hx := by
  simp only [chartLocalClass]
  repeat rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp]
  apply DFunLike.congr_fun
  apply congrArg (relativeHomologyMap ℤ (2 * N))
  apply MorphismProperty.Arrow.Hom.ext
  · ext w
    apply Subtype.ext
    change h (h.symm (φ.symm w.1.1)) = φ.symm w.1.1
    exact h.apply_symm_apply _
  · ext w
    change h (h.symm (φ.symm w.1)) = φ.symm w.1
    exact h.apply_symm_apply _

private theorem projection_naturality (R : Type) [CommRing R]
    {P Q : TopPair} (n : ℕ) (p : P ⟶ Q) (z : Homology R P.fst n) :
    relativeHomologyMap R n p ((relativeHomologyProjection R P n).hom z) =
      (relativeHomologyProjection R Q n).hom
        (homologyMap R n (TopPair.Hom.fst p) z) := by
  have h := (CategoryTheory.Limits.coker.π (C := ChainCategory R)).naturality
    ((chainPairFunctor R).map p)
  change singularChainComplexMap R (TopPair.Hom.fst p) ≫ relativeChainProjection R Q =
    relativeChainProjection R P ≫ (relativeChainFunctor R).map p at h
  change ((HomologicalComplex.homologyMap (relativeChainProjection R P) n ≫
    HomologicalComplex.homologyMap ((relativeChainFunctor R).map p) n).hom) z =
    ((HomologicalComplex.homologyMap (singularChainComplexMap R (TopPair.Hom.fst p)) n ≫
    HomologicalComplex.homologyMap (relativeChainProjection R Q) n).hom) z
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]


/-- The normalization hypothesis on all complex charts is preserved by a complex diffeomorphism.
This uses chart transport, with no chart-independence or fundamental-class existence theorem. -/
private theorem holomorphic_pushforward_local_classes (N : ℕ)
    {M : Type} [TopologicalSpace M] [T1Space M] [ChartedSpace (Fin N → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin N → ℂ) ω M]
    (η : Homology ℤ (TopCat.of M) (2 * N))
    (hη : ∀ (x : M) (φ : OpenPartialHomeomorph M (Fin N → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω M → ∀ hx : x ∈ φ.source,
      (relativeHomologyProjection ℤ (pointComplementPair x) (2 * N)).hom η =
        chartLocalClass N φ x hx)
    (f : Diffeomorph 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin N → ℂ) M M ⊤) :
    ∀ (y : M) (φ : OpenPartialHomeomorph M (Fin N → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω M → ∀ hy : y ∈ φ.source,
      (relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom
        (homologyMap ℤ (2 * N) (TopCat.ofHom f.toHomeomorph.toContinuousMap) η) =
          chartLocalClass N φ y hy := by
  intro y φ hφ hy
  obtain ⟨x, rfl⟩ := f.toEquiv.surjective y
  let p : pointComplementPair x ⟶ pointComplementPair (f x) :=
    TopPair.ofSubsetHom (TopCat.ofHom f.toHomeomorph.toContinuousMap)
      (fun _ hz he => hz (f.injective he))
  calc
    _ = relativeHomologyMap ℤ (2 * N) p
        ((relativeHomologyProjection ℤ (pointComplementPair x) (2 * N)).hom η) :=
      (projection_naturality ℤ (2 * N) p η).symm
    _ = relativeHomologyMap ℤ (2 * N) p
        (chartLocalClass N (f.toHomeomorph.transOpenPartialHomeomorph φ) x hy) :=
      congrArg (relativeHomologyMap ℤ (2 * N) p)
        (hη x (f.toHomeomorph.transOpenPartialHomeomorph φ)
          (Diffeomorph.transOpenPartialHomeomorph_mem_maximalAtlas f le_top hφ) hy)
    _ = chartLocalClass N φ (f x) hy := by
      exact chartLocalClass_homeomorph N f.toHomeomorph φ x hy

/-- A holomorphic automorphism of the complex projective line preserves its integral complex
fundamental class, transported to integral singular homology. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class"]
theorem projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class :
    let S := AlgebraicGeometry.Spec (CommRingCat.of ℂ)
    let Y : CategoryTheory.Over S :=
      CategoryTheory.Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    letI : SmoothOfRelativeDimension 1 Y.hom :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    ∀ (ηₘ : AlgebraicTopology.Singular.Homology ℤ
        (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2),
      (∀ (x : AlgebraicGeometry.ComplexPoint Y)
          (φ : OpenPartialHomeomorph (AlgebraicGeometry.ComplexPoint Y) (Fin 1 → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
          (AlgebraicGeometry.ComplexPoint Y) →
        ∀ hx : x ∈ φ.source,
          (AlgebraicTopology.Singular.relativeHomologyProjection ℤ
            (AlgebraicTopology.Singular.pointComplementPair x) 2).hom ηₘ =
            HodgeAtoms.chartLocalClass 1 φ x hx) →
      ∀ (f : Diffeomorph 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
          (AlgebraicGeometry.ComplexPoint Y)
          (AlgebraicGeometry.ComplexPoint Y) ⊤),
      let η : AlgebraicTopology.Singular.IntegralSingularHomology 2
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) :=
        (HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).symm ηₘ
      HodgeAtoms.IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom f.toHomeomorph.toContinuousMap) η = η := by
  intro S Y ηₘ hηₘ f
  let : SmoothOfRelativeDimension 1 Y.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  let : IsProjective Y.hom :=
    ⟨⟨{
      ambientDimension := 1
      immersion := 𝟙 Y.left
      immersion_toBase := Category.id_comp _ }⟩⟩
  let : ConnectedSpace Y.left := HodgeAtoms.projective_line_connected
  let F : TopCat.of (AlgebraicGeometry.ComplexPoint Y) ⟶
      TopCat.of (AlgebraicGeometry.ComplexPoint Y) := TopCat.ofHom f.toHomeomorph.toContinuousMap
  have hpres := holomorphic_pushforward_local_classes 1 ηₘ hηₘ f
  obtain ⟨_, _, huniq⟩ := integral_complex_fundamental_class 1 Y
  have heq : AlgebraicTopology.Singular.homologyMap ℤ 2 F ηₘ = ηₘ :=
    (huniq _ hpres).trans (huniq _ hηₘ).symm
  apply (IntegralKronecker.homologyComparison
    (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).injective
  change IntegralKronecker.homologyComparison _ 2
      (IntegralKronecker.integralHomologyMap 2 F
        ((IntegralKronecker.homologyComparison _ 2).symm ηₘ)) =
    IntegralKronecker.homologyComparison _ 2
      ((IntegralKronecker.homologyComparison _ 2).symm ηₘ)
  rw [IntegralKronecker.homologyComparison_naturality, AddEquiv.apply_symm_apply]
  exact heq

end HodgeAtoms
