module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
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
import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import Mathlib.Data.Finsupp.Interval
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.cap_injective
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.cap_coefficient_change
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.zero_locus_cap_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_base_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Bundle
open AlgebraicTopology.Singular
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The chart-normalized Euler class of the analytic cubic twist is the integral exponential
class and caps to the cubic. Its rationalization is characterized by the rational cap identity. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization"]
theorem cap_characterization
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 : Over (Spec ↧ℂ) :=
      Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
    let e : Proj A ≅ P5.left := Classical.choose cubicAmbientProjectiveSpaceComparison
    let F3 : (Proj A).Modules := Proj.twistingSheaf A 3
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A) F3 :=
      projectiveSpaceTwistInvertible 3
    let O3 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj ⟨F3, inferInstance⟩
    let L3 := generalAnalyticLineBundle P5 O3
    let I := 𝓘(ℂ, Fin 5 → ℂ)
    letI : SmoothOfRelativeDimension 5 P5.hom :=
      projective_space_smooth_relative_dimension 5
    letI : T2Space (ComplexPoint P5) := inferInstance
    letI : SecondCountableTopology (ComplexPoint P5) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
    letI : IsManifold I ω (ComplexPoint P5) := inferInstance
    let P := ComplexPoint P5
    letI : TopologicalSpace L3.TotalSpace := VectorBundleCore.toTopologicalSpace L3
    letI : L3.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O3).1 5
    letI : VectorBundle ℝ ℂ L3.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ L3.Fiber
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
    let f : ∀ j : Fin 6, Γ(P5.left, V j) := fun j =>
      e.inv.app _ (Proj.awayToSection A (MvPolynomial.X j)
        (HomogeneousLocalization.Away.mk A (hx j) 3 F (by simpa only [smul_eq_mul, mul_one] using hhom)))
    let σ3 : ∀ j : Fin 6, Γ(F3, Proj.basicOpen A (MvPolynomial.X j)) := fun j =>
      AlgebraicGeometry.Proj.twistingSheaf.chartGenerator (𝒜 := A) 3
        (MvPolynomial.X j) (hx j) (Proj.basicOpen A (MvPolynomial.X j)) le_rfl
    let τ3 : ∀ j : Fin 6, Γ(O3.obj, V j) := fun j =>
      AlgebraicGeometry.Scheme.Hom.pullbackSections e.inv F3
        (Proj.basicOpen A (MvPolynomial.X j)) (σ3 j)
    let t3 := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible O3.obj
    let c3 : Fin 6 → P → ℂ := fun j z =>
      Point.evaluate (V j ⊓ t3.X (L3.indexAt z))
        (Scheme.Modules.trivializationCoordinate O3.obj (t3.iso (L3.indexAt z))
          (homOfLE inf_le_right)
          (O3.obj.presheaf.map (homOfLE inf_le_left).op (τ3 j))) z
    ∀ sF : ContMDiffSection I ℂ ω L3.Fiber,
      (∀ (j : Fin 6) (z : P), z ∈ Point.overOpen (V j) →
        (sF z : ℂ) = Point.evaluate (V j) (f j) z * c3 j z) →
      {z : P | sF z = 0} = Set.range ι →
      TauCeti.IsRegularSectionParameter (Fin 5 → ℂ) (Λ := Unit) (M := P) (B := P) (F := ℂ)
        (E := L3.Fiber) (fun z : P × Unit => z.1) (fun z : P × Unit => sF z.1) () →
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
      let o : TauCeti.VectorBundleOrientation ℂ L3.Fiber (Fin (1 + 1)) :=
        (TauCeti.VectorBundleOrientation.complex ℂ L3.Fiber).reindex
          (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
      let eChart : Cohomology ℤ (TopCat.of P) 2 :=
        (cochainModelComparison ℤ (TopCat.of P) 2).inv
          (-((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ (TopCat.of P)).1).hom
              (o.eulerClass Complex.finrank_real_complex))
      eChart = integralFirstChernClass 5 P L3.Fiber ∧
      standardCapCohomologyLinear ℤ (TopCat.of P) 2 8 eChart cP = homologyMap ℤ 8 ι cX ∧
      ∀ κ : Cohomology ℚ (TopCat.of P) 2,
        standardCapCohomologyLinear ℚ (TopCat.of P) 2 8 κ (toQ (TopCat.of P) (2 + 8) cP) =
            toQ (TopCat.of P) 8 (homologyMap ℤ 8 ι cX) ↔
          κ = integralToRationalCohomology (TopCat.of P) 2
            (integralFirstChernClass 5 P L3.Fiber) := by
  intro A P5 e F3 O3 L3 I P X iOver ι toQ
  intro hx V f σ3 τ3 t3 c3 sF hsF hzero hreg cP hcP cX hcX o eChart
  letI : SmoothOfRelativeDimension 5 P5.hom :=
    projective_space_smooth_relative_dimension 5
  letI : SecondCountableTopology P :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) P
  letI : TopologicalSpace L3.TotalSpace := VectorBundleCore.toTopologicalSpace L3
  letI : L3.IsContMDiff I ω := (algebraicLineBundleCore_isHolomorphic P5 O3).1 5
  letI : VectorBundle ℝ ℂ L3.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ L3.Fiber
  have hE : eChart = integralFirstChernClass 5 P L3.Fiber := by
    have h := complexLineBundleC1_eq_neg_tauCetiEuler 5 P L3.Fiber
    exact (congrArg (fun a => (cochainModelComparison ℤ (TopCat.of P) 2).inv a) h.symm).trans
      (Iso.hom_inv_id_apply (cochainModelComparison ℤ (TopCat.of P) 2) _)
  let capQ (κ : Cohomology ℚ (TopCat.of P) 2) :=
    standardCapCohomologyLinear ℚ (TopCat.of P) 2 8 κ (toQ (TopCat.of P) (2 + 8) cP)
  -- Remaining geometric steps: oriented zero locus, change of coefficients, and duality.
  have hgeom :
      standardCapCohomologyLinear ℤ (TopCat.of P) 2 8 eChart cP = homologyMap ℤ 8 ι cX ∧
      capQ (integralToRationalCohomology (TopCat.of P) 2 eChart) =
        toQ (TopCat.of P) 8 (standardCapCohomologyLinear ℤ (TopCat.of P) 2 8 eChart cP) ∧
      Function.Injective capQ := by
    letI : IsProjective P5.hom :=
      ⟨⟨5, 𝟙 _, Category.id_comp _⟩⟩
    letI : ConnectedSpace (Proj A) :=
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 5).2
    letI : ConnectedSpace P5.left :=
      (CategoryTheory.Iso.schemeIsoToHomeo e).connectedSpace_iff.mp inferInstance
    have hinj : Function.Injective capQ := capQ_injective P5 cP hcP
    have hcoeff : capQ (integralToRationalCohomology (TopCat.of P) 2 eChart) =
        toQ (TopCat.of P) 8 (standardCapCohomologyLinear ℤ (TopCat.of P) 2 8 eChart cP) :=
      cap_coefficient_change (TopCat.of P) 2 8 eChart cP
    letI : SmoothOfRelativeDimension 4 X.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    have hleft : iOver.left = cubicHypersurfaceInclusion F hF hhom ≫ e.hom := rfl
    haveI : AlgebraicGeometry.IsClosedImmersion iOver.left := by
      haveI := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
      rw [hleft]
      infer_instance
    have hι : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 4 → ℂ) I ω ι :=
      closedImmersion_complexPoint_isSmoothEmbedding iOver 5 4
    letI : IsProjective X.hom :=
      cubicHypersurface_isProjective F hF hhom hsmooth
    letI : T2Space (ComplexPoint X) := AlgebraicGeometry.IsProjective.complexPoint_t2Space
    letI : ∀ x : P, FiniteDimensional ℂ (L3.Fiber x) :=
      fun _ => inferInstanceAs (FiniteDimensional ℂ ℂ)
    have hcap : standardCapCohomologyLinear ℤ (TopCat.of P) 2 8 eChart cP =
        homologyMap ℤ 8 ι cX :=
      zeroLocusCap_identity sF ι hι hzero hreg cP hcP cX hcX
    exact ⟨hcap, hcoeff, hinj⟩
  obtain ⟨hcap, hcoeff, hinj⟩ := hgeom
  refine ⟨hE, hcap, fun κ => ?_⟩
  rw [hcap, hE] at hcoeff
  exact ⟨fun hκ => hinj (hκ.trans hcoeff.symm), fun hκ => (congrArg capQ hκ).trans hcoeff⟩

end HodgeAtoms
