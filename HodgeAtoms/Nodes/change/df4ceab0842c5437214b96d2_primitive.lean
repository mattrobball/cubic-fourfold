module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.proj_smooth_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import Mathlib.Data.Finsupp.Interval
import HodgeAtoms.Nodes.change.df4ceab0842c5437214b96d2_primitive_helpers

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "change.df4ceab0842c5437214b96d2_primitive"]
theorem «change.df4ceab0842c5437214b96d2_primitive» (n : ℕ) (hn : 1 ≤ n) :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
    let P : Over (Spec ↧ℂ) :=
      Over.mk (Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))))
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P.left :=
      ⟨Proj.twistingSheaf A 1,
        standardProjectiveO1_isInvertible n⟩
    let L_an := HodgeAtoms.generalAnalyticLineBundle P O1
    letI : SmoothOfRelativeDimension n P.hom := by
      exact proj_smooth_transport n
    letI : T2Space (ComplexPoint P) := by
      have h : IsSeparated (Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))) := inferInstance
      haveI : IsSeparated P.hom := h
      exact HodgeAtoms.separated_analytic_points_t2 P
    letI : SecondCountableTopology (ComplexPoint P) := by
      have h : QuasiCompact (Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))) := inferInstance
      haveI : QuasiCompact P.hom := h
      haveI : Smooth P.hom := SmoothOfRelativeDimension.smooth n P.hom
      exact HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable P
    letI : ContMDiffVectorBundle ω ℂ L_an.Fiber 𝓘(ℂ, Fin n → ℂ) := by
      haveI : L_an.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω :=
        (HodgeAtoms.algebraicLineBundleCore_isHolomorphic P O1).1 n
      infer_instance
    let c₁ := HodgeAtoms.integralFirstChernClass n (ComplexPoint P) L_an.Fiber
    ∃ m : Cohomology ℤ (TopCat.of (ComplexPoint P)) 2 →+ ℤ, m c₁ = 1 := by
  obtain ⟨m, hm⟩ := HodgeAtoms.primitive_all n hn
  intro A P O1 L_an
  haveI : SmoothOfRelativeDimension n P.hom := proj_smooth_transport n
  haveI : T2Space (ComplexPoint P) := by
    have h : IsSeparated (Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))) := inferInstance
    haveI : IsSeparated P.hom := h
    exact HodgeAtoms.separated_analytic_points_t2 P
  haveI : SecondCountableTopology (ComplexPoint P) := by
    have h : QuasiCompact (Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))) := inferInstance
    haveI : QuasiCompact P.hom := h
    haveI : Smooth P.hom := SmoothOfRelativeDimension.smooth n P.hom
    exact HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable P
  haveI : ContMDiffVectorBundle ω ℂ L_an.Fiber 𝓘(ℂ, Fin n → ℂ) := by
    haveI : L_an.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω :=
      (HodgeAtoms.algebraicLineBundleCore_isHolomorphic P O1).1 n
    infer_instance
  refine ⟨m, ?_⟩
  rw [← hm]
  congr 1
