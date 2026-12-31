module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
public import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance
public import Other.AlgebraicTopology.LocalHomology.ChartPointClassNormalization
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

/-!
# The integral fundamental class of the complex points of a smooth projective variety

Let `Y` be a smooth connected projective variety over `ℂ` of complex dimension `N`, and
`X = Y(ℂ)` with its analytic topology and complex manifold structure (HodgeConjecture's
`ComplexPoint`). For a holomorphic chart `φ` and a point `x` in its source, `chartLocalClass`
is the class `o_{φ,x}` in `H_{2N}(X, X ∖ {x}; ℤ)`, built from HodgeConjecture's normalized
complex generator `standardComplexLocalClass ℤ N`: translate it to `φ x`, pull it back along
the point-excision map, and transport it by `φ⁻¹` and inclusion. The main theorem says that
exactly one integral class `c ∈ H_{2N}(X; ℤ)` restricts to `o_{φ,x}` at every point and for
every holomorphic chart. It is reduced to three children: chart independence of `o_{φ,x}`,
local consistency of the family `x ↦ o_x`, and the existence and uniqueness of a global class
restricting to a locally consistent family on a compact Hausdorff space with complex charts.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular Filter
open scoped Manifold ContDiff

namespace HodgeAtoms











/-- The integral fundamental class of the complex points of a smooth connected projective
variety `Y` over `ℂ` of complex dimension `N` is fixed by the complex orientation: there is a
unique `c ∈ H_{2N}(Y(ℂ); ℤ)` whose image in `H_{2N}(Y(ℂ), Y(ℂ) ∖ {x}; ℤ)` is the chart class
`o_{φ,x}` at every point `x` and for every holomorphic chart `φ` containing `x`. Here `Y(ℂ)`
carries the analytic topology and the complex charted space structure of HodgeConjecture's
`ComplexPoint`; `chartLocalClass` is built from HodgeConjecture's
`standardComplexLocalClass ℤ N`, so no homology class, local generator, or existence or
uniqueness of a fundamental class is supplied. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class"]
theorem integral_complex_fundamental_class (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left] :
    ∃! c : Homology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N),
      ∀ (x : AlgebraicGeometry.ComplexPoint Y)
        (φ : OpenPartialHomeomorph (AlgebraicGeometry.ComplexPoint Y) (Fin N → ℂ)),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω (AlgebraicGeometry.ComplexPoint Y) →
        ∀ hx : x ∈ φ.source,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * N)).hom c =
            chartLocalClass N φ x hx := by
  -- Existence and uniqueness of a global class with given locally consistent local images
  -- (Hatcher 3.27(a) with `A = M`): Tau Ceti's theorem through the HC <-> TC comparison.
  have hglue : ∀ (μ : ∀ x : AlgebraicGeometry.ComplexPoint Y,
        RelativeHomology ℤ (pointComplementPair x) (2 * N))
      (hμ : ∀ x : AlgebraicGeometry.ComplexPoint Y, ∃ W : Set (AlgebraicGeometry.ComplexPoint Y),
        IsOpen W ∧ x ∈ W ∧ ∃ ν : RelativeHomology ℤ
          (TopPair.ofSubset (X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)) Wᶜ) (2 * N),
          ∀ (y : AlgebraicGeometry.ComplexPoint Y) (hy : y ∈ W),
            relativeHomologyMap ℤ (2 * N) (supportInclusionPairMap
              (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (Set.singleton_subset_iff.mpr hy)) ν =
              μ y),
      ∃! c : Homology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N),
        ∀ x : AlgebraicGeometry.ComplexPoint Y,
          (relativeHomologyProjection ℤ (pointComplementPair x) (2 * N)).hom c = μ x := by
    intro μ hμ
    let M := AlgebraicGeometry.ComplexPoint Y
    -- Hatcher 3.27(a) with `A = M`: Tau Ceti's theorem through the HC <-> TC comparison.
    have hn : Module.finrank ℝ (Fin N → ℂ) = 2 * N := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex, mul_comm]
    generalize 2 * N = n at μ hμ hn ⊢
    let b := fun (Q : TopPair.{0}) ↦ relativeHomologyTauCetiIso ℤ Q n
    have hTC : ∀ {S T : Set M} (hST : S ⊆ T),
        TauCeti.localHomologyRestriction (ModuleCat.of ℤ ℤ) hST n =
          TopPair.singularHomologyMap (supportInclusionPairMap (TopCat.of M) hST)
            (ModuleCat.of ℤ ℤ) n := by
      intro S T hST
      rw [TauCeti.localHomologyRestriction_def]
      congr 1
      apply MorphismProperty.Arrow.Hom.ext
      · ext a; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply (𝟙 (TopCat.of M)) _ a)
      · ext a; exact TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of M)) _ a
    have hnat : ∀ {Q Q' : TopPair.{0}} (f : Q ⟶ Q') (c : RelativeHomology ℤ Q n),
        (b Q').hom (relativeHomologyMap ℤ n f c) =
          TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) n ((b Q).hom c) := fun f c ↦
      ConcreteCategory.congr_hom (relativeHomologyTauCetiIso_naturality ℤ f n) c
    obtain ⟨γ, hγ, hγu⟩ := TauCeti.existsUnique_localHomologyRestriction_eq_of_isCompact
      (E := Fin N → ℂ) (ModuleCat.of ℤ ℤ) (n := n) hn (isCompact_univ (X := M))
      (fun x ↦ (b _).hom (μ x)) (fun x _ ↦ by
        obtain ⟨W, hW, hxW, ν, hν⟩ := hμ x
        refine ⟨W, by rw [nhdsWithin_univ]; exact hW.mem_nhds hxW, (b _).hom ν, fun y hy _ ↦ ?_⟩
        rw [← hν y hy, hTC]
        exact (hnat _ ν).symm)
    -- The quotient map `H_n(M) → H_n(M, M ∖ M)` is an isomorphism.
    let P := TopPair.ofSubset ((Set.univ : Set (TopCat.of M))ᶜ)
    have : IsEmpty P.snd := by
      simp only [P, Set.compl_univ]
      exact inferInstanceAs (IsEmpty (∅ : Set M))
    let π := P.singularHomologyπ (ModuleCat.of ℤ ℤ) n
    have hπ : ∀ (x : M) (c : Homology ℤ (TopCat.of M) n),
        (b _).hom ((relativeHomologyProjection ℤ (pointComplementPair x) n).hom c) =
          TauCeti.localHomologyRestriction (ModuleCat.of ℤ ℤ) (Set.subset_univ {x}) n (π c) := by
      intro x c
      have h1 := ConcreteCategory.congr_hom
        (relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℤ (pointComplementPair x) n) c
      have h2 := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
        (supportInclusionPairMap (TopCat.of M) (Set.subset_univ {x})) (ModuleCat.of ℤ ℤ) n) c
      rw [hTC]
      refine (Eq.trans rfl h1).trans (Eq.trans ?_ (h2.trans rfl))
      change _ = ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
        (ModuleCat.of ℤ ℤ) n) ((SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of M)))
          (ModuleCat.of ℤ ℤ) n) c)
      simp only [CategoryTheory.Functor.map_id, SSet.homologyMap_id]
      rfl
    have hiff : ∀ c : Homology ℤ (TopCat.of M) n,
        (∀ x : M, (relativeHomologyProjection ℤ (pointComplementPair x) n).hom c = μ x) ↔
          ∀ x (hx : x ∈ Set.univ), TauCeti.localHomologyRestriction (ModuleCat.of ℤ ℤ)
            (Set.singleton_subset_iff.2 hx) n (π c) = (b _).hom (μ x) := by
      intro c
      refine ⟨fun h x _ ↦ by rw [← h x, hπ], fun h x ↦ (b _).toLinearEquiv.injective ?_⟩
      change (b _).hom _ = (b _).hom _
      rw [hπ]
      exact h x (Set.mem_univ x)
    refine ⟨(asIso π).inv γ, (hiff _).2 ?_, fun c hc ↦ ?_⟩
    · rw [show π ((asIso π).inv γ) = γ from (asIso π).inv_hom_id_apply γ]
      exact hγ
    · have := hγu (π c) ((hiff c).1 hc)
      rw [← this]
      exact ((asIso π).hom_inv_id_apply c).symm
  obtain ⟨c, hc, huniq⟩ := hglue
    (fun x : AlgebraicGeometry.ComplexPoint Y =>
      chartLocalClass N (chartAt (Fin N → ℂ) x) x (mem_chart_source _ x))
    (fun x => chartLocalClass_locally_consistent N x)
  refine ⟨c, fun x φ hφ hx => ?_, fun c' hc' => huniq c' fun x => ?_⟩
  · rw [hc x]
    exact chartLocalClass_eq N _ φ (IsManifold.chart_mem_maximalAtlas x) hφ x
      (mem_chart_source _ x) hx
  · exact hc' x _ (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)

end HodgeAtoms
