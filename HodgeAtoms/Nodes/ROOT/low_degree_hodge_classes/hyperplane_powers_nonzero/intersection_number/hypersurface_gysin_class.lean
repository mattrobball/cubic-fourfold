module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Data.Finsupp.Interval

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a smooth cubic hypersurface in complex projective five-space, the rational cohomology
class whose cap product with the ambient fundamental class is the pushforward of the hypersurface
fundamental class is three times the rational first Chern class of the Serre twisting bundle. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class"]
theorem hypersurface_gysin_class
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let e : Proj A ≅ P5.left := Classical.choose cubicAmbientProjectiveSpaceComparison
    let F1 : (Proj A).Modules := Proj.twistingSheaf A 1
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F1 :=
      projectiveSpaceTwistInvertible 1
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      ⟨(Scheme.Modules.pullback e.inv).obj F1, inferInstance⟩
    let L1 := generalAnalyticLineBundle P5 O1
    let I := 𝓘(ℂ, Fin 5 → ℂ)
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    letI : T2Space (ComplexPoint P5) := inferInstance
    letI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    letI : IsManifold I ω (ComplexPoint P5) := inferInstance
    let P := ComplexPoint P5
    letI : TopologicalSpace L1.TotalSpace := VectorBundleCore.toTopologicalSpace L1
    letI : L1.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O1).1 5
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : SmoothOfRelativeDimension 4 X.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective X.hom := cubicHypersurface_isProjective F hF hhom hsmooth
    let iOver : X ⟶ P5 := Over.homMk (cubicHypersurfaceInclusion F hF hhom ≫ e.hom) (by
      have h := cubicAmbientProjectiveSpaceComparison
      have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
        (Classical.choose h) (Classical.choose_spec h)
      simpa [P5, e, Category.assoc] using hi)
    let ι : TopCat.of (ComplexPoint X) ⟶ TopCat.of P := complexAnalytification.map iOver
    let toQ : ∀ (T : TopCat.{0}) (n : ℕ), Homology ℤ T n →+ Homology ℚ T n := fun T n =>
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n
    have hx : ∀ j : Fin 6, MvPolynomial.X j ∈ A 1 := fun j =>
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
    let V : Fin 6 → P5.left.Opens := fun j =>
      e.inv ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X j)
    ∀ cP : Homology ℤ (TopCat.of P) (2 * 5),
        (∀ (x : P) (φ : OpenPartialHomeomorph P (Fin 5 → ℂ)),
          φ ∈ IsManifold.maximalAtlas I ω P → ∀ hx : x ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 5)).hom cP =
              chartLocalClass 5 φ x hx) →
      ∀ cX : Homology ℤ (TopCat.of (ComplexPoint X)) (2 * 4),
        (∀ (x : ComplexPoint X) (φ : OpenPartialHomeomorph (ComplexPoint X) (Fin 4 → ℂ)),
          φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω (ComplexPoint X) → ∀ hx : x ∈ φ.source,
            (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 4)).hom cX =
              chartLocalClass 4 φ x hx) →
      ∀ κ : Cohomology ℚ (TopCat.of P) 2,
        standardCapCohomologyLinear ℚ (TopCat.of P) 2 8 κ (toQ (TopCat.of P) (2 + 8) cP) =
            toQ (TopCat.of P) 8 (homologyMap ℤ 8 ι cX) ↔
          κ = 3 • integralToRationalCohomology (TopCat.of P) 2
            (integralFirstChernClass 5 P L1.Fiber) := by
  intro A P5 e F1 O1 L1 I P X iOver ι toQ _hx _V cP hcP cX hcX κ
  obtain ⟨_sF, _hval, _hzero, _hreg, hiff⟩ := zero_locus_class F hF hhom hsmooth
  obtain hTwist := twist_chern_class
  dsimp only at hTwist
  exact (hiff cP hcP cX hcX κ).trans (by simp only [hTwist]; exact Iff.rfl)

end HodgeAtoms
