module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Every integral degree-2 homology class of the complex points of a smooth
connected projective complex curve is an integer multiple of the integral
fundamental class. -/
@[blueprint "curve_fundamental_class_h2_generates"]
theorem curveFundamentalClassH2Generates
    {Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    [AlgebraicGeometry.SmoothOfRelativeDimension 1 Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left]
    (z : ↑(AlgebraicTopology.Singular.Homology ℤ
      (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2)) :
    ∃ m : ℤ, z = m •
      Classical.choose (integral_complex_fundamental_class 1 Y) := by
  haveI : AlgebraicGeometry.Smooth Y.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth 1 Y.hom
  have hInt : AlgebraicGeometry.IsIntegral Y.left :=
    Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace Y.hom
  haveI : AlgebraicGeometry.IsIntegral Y.left := hInt
  haveI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    complexPoint_connectedSpace Y
  obtain ⟨x⟩ : Nonempty (AlgebraicGeometry.ComplexPoint Y) := inferInstance
  let φ := chartAt (Fin 1 → ℂ) x
  have hx : x ∈ φ.source := mem_chart_source _ x
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω
      (AlgebraicGeometry.ComplexPoint Y) :=
    IsManifold.chart_mem_maximalAtlas x
  have hc := (Classical.choose_spec (integral_complex_fundamental_class 1 Y)).1
    x φ hφ hx
  obtain ⟨m, hm⟩ := (chartLocalClass_zsmul_bijective 1 φ x hx).2
    ((relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom z)
  -- Transport of HodgeConjecture's projection to Tau Ceti's local homology.
  let M := AlgebraicGeometry.ComplexPoint Y
  let b := fun (Q : TopPair.{0}) ↦ relativeHomologyTauCetiIso ℤ Q (2 * 1)
  have hTC : ∀ {S T : Set M} (hST : S ⊆ T),
      TauCeti.localHomologyRestriction (ModuleCat.of ℤ ℤ) hST (2 * 1) =
        TopPair.singularHomologyMap (supportInclusionPairMap (TopCat.of M) hST)
          (ModuleCat.of ℤ ℤ) (2 * 1) := by
    intro S T hST
    rw [TauCeti.localHomologyRestriction_def]
    congr 1
    apply MorphismProperty.Arrow.Hom.ext
    · ext a; exact Subtype.ext (TopPair.ofSubsetMap_snd_apply (𝟙 (TopCat.of M)) _ a)
    · ext a; exact TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of M)) _ a
  let P := TopPair.ofSubset ((Set.univ : Set (TopCat.of M))ᶜ)
  let π := P.singularHomologyπ (ModuleCat.of ℤ ℤ) (2 * 1)
  have hπ : ∀ u : ↑(AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) (2 * 1)),
      (b _).hom ((relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom u) =
        TauCeti.localHomologyRestriction (ModuleCat.of ℤ ℤ) (Set.subset_univ {x})
          (2 * 1) (π u) := by
    intro u
    have h1 := ConcreteCategory.congr_hom
      (relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℤ
        (pointComplementPair x) (2 * 1)) u
    have h2 := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality
      (supportInclusionPairMap (TopCat.of M) (Set.subset_univ {x}))
      (ModuleCat.of ℤ ℤ) (2 * 1)) u
    rw [hTC]
    refine (Eq.trans rfl h1).trans (Eq.trans ?_ (h2.trans rfl))
    change _ = ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
      (ModuleCat.of ℤ ℤ) (2 * 1))
      ((SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of M)))
        (ModuleCat.of ℤ ℤ) (2 * 1)) u)
    simp only [CategoryTheory.Functor.map_id, SSet.homologyMap_id]
    rfl
  have hn : Module.finrank ℝ (Fin 1 → ℂ) = 2 * 1 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have hinjTC := TauCeti.singularHomologyToLocalHomology_injective
    (ModuleCat.of ℤ ℤ) (E := Fin 1 → ℂ) hn x
  have hinjHC : Function.Injective
      (fun u : ↑(AlgebraicTopology.Singular.Homology ℤ (TopCat.of M) (2 * 1)) =>
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom u) := by
    intro u v huv
    have huv' : (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom u =
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom v := huv
    have hau := TauCeti.singularHomologyToLocalHomology_apply
      (ModuleCat.of ℤ ℤ) x u
    have hav := TauCeti.singularHomologyToLocalHomology_apply
      (ModuleCat.of ℤ ℤ) x v
    apply hinjTC
    rw [hau, hav, ← hπ u, ← hπ v, huv']
  have hHCeq : (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom z =
      (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom
        (m • Classical.choose (integral_complex_fundamental_class 1 Y)) := by
    have hsmul : (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom
        (m • Classical.choose (integral_complex_fundamental_class 1 Y)) =
        m • (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 1)).hom
          (Classical.choose (integral_complex_fundamental_class 1 Y)) :=
      map_zsmul _ _ _
    exact hm.symm.trans ((congrArg (fun w => m • w) hc.symm).trans hsmul.symm)
  exact ⟨m, hinjHC hHCeq⟩

end HodgeAtoms
