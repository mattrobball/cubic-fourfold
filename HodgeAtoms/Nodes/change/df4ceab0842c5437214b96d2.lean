module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.twist_comparison.proj_smooth_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
import HodgeAtoms.Nodes.change.df4ceab0842c5437214b96d2_h2iso
import HodgeAtoms.Nodes.change.df4ceab0842c5437214b96d2_primitive
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import Mathlib.Data.Finsupp.Interval

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "change.df4ceab0842c5437214b96d2"]
theorem «change.df4ceab0842c5437214b96d2» :
    let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P : Over (Spec ↧ℂ) :=
      Over.mk (Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))))
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P.left :=
      ⟨Proj.twistingSheaf A 1,
        HodgeAtoms.projectiveSpaceTwistInvertible 1⟩
    let L := HodgeAtoms.generalAnalyticLineBundle P O1
    letI : SmoothOfRelativeDimension 5 P.hom := by
      exact proj_smooth_transport 5
    letI : T2Space (ComplexPoint P) := by
      have h : IsSeparated (Proj.toSpecZero A ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))) := inferInstance
      haveI : IsSeparated P.hom := h
      exact HodgeAtoms.separated_analytic_points_t2 P
    letI : SecondCountableTopology (ComplexPoint P) := by
      obtain ⟨e, he⟩ := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
      have hproj : IsProjective P.hom :=
        ⟨⟨5, e.hom, he⟩⟩
      haveI : IsProjective P.hom := hproj
      exact ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P)
    letI : ContMDiffVectorBundle ω ℂ L.Fiber 𝓘(ℂ, Fin 5 → ℂ) := by
      haveI : L.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
        (HodgeAtoms.algebraicLineBundleCore_isHolomorphic P O1).1 5
      infer_instance
    ∃ e : ℤ ≃+ Cohomology ℤ (TopCat.of (ComplexPoint P)) 2,
      ∀ k : ℤ, e k = k •
        HodgeAtoms.integralFirstChernClass 5 (ComplexPoint P) L.Fiber := by
  obtain ⟨m, hm⟩ := «change.df4ceab0842c5437214b96d2_primitive» 5 (by norm_num)
  intro A P O1 L
  haveI : SmoothOfRelativeDimension 5 P.hom := proj_smooth_transport 5
  haveI : T2Space (ComplexPoint P) := by
    have h : IsSeparated (Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))) := inferInstance
    haveI : IsSeparated P.hom := h
    exact HodgeAtoms.separated_analytic_points_t2 P
  haveI : SecondCountableTopology (ComplexPoint P) := by
    obtain ⟨e, he⟩ := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
    have hproj : IsProjective P.hom :=
      ⟨⟨5, e.hom, he⟩⟩
    haveI : IsProjective P.hom := hproj
    exact ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P)
  haveI : ContMDiffVectorBundle ω ℂ L.Fiber 𝓘(ℂ, Fin 5 → ℂ) := by
    haveI : L.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
      (HodgeAtoms.algebraicLineBundleCore_isHolomorphic P O1).1 5
    infer_instance
  obtain ⟨Φ⟩ : Nonempty (Cohomology ℤ (TopCat.of (ComplexPoint P)) 2 ≃+ ℤ) :=
    «change.df4ceab0842c5437214b96d2_h2iso»
  have hm' : m (HodgeAtoms.integralFirstChernClass 5 (ComplexPoint P) L.Fiber) = 1 := hm
  set c1 := HodgeAtoms.integralFirstChernClass 5 (ComplexPoint P) L.Fiber with hc1
  set a : ℤ := Φ c1 with ha
  set n : ℤ := m (Φ.symm 1) with hn
  have hna : a * n = 1 := by
    have hf : ∀ y : ℤ, m (Φ.symm y) = y * n := by
      intro y
      have h1 : (y : ℤ) = y • (1 : ℤ) := by simp
      conv_lhs => rw [h1]
      rw [map_zsmul, map_zsmul, zsmul_eq_mul, hn]
      rfl
    have hΦ : Φ.symm a = c1 := by
      rw [ha]
      exact Φ.symm_apply_apply c1
    rw [← hΦ] at hm'
    rw [← hm']
    exact (hf a).symm
  have hunit : IsUnit a := ⟨⟨a, n, hna, by rw [mul_comm]; exact hna⟩, rfl⟩
  have haCases : a = 1 ∨ a = -1 := Int.isUnit_iff.mp hunit
  rcases haCases with ha1 | haN1
  · refine ⟨Φ.symm, ?_⟩
    intro k
    have hc : c1 = Φ.symm 1 := by
      have : Φ c1 = 1 := ha1
      have h2 : Φ.symm (Φ c1) = c1 := Φ.symm_apply_apply c1
      rw [this] at h2
      exact h2.symm
    have h3 : (k : ℤ) = k • (1 : ℤ) := by simp
    conv_lhs => rw [h3]
    rw [map_zsmul, hc]
  · have hneg : Φ.symm (-1) = c1 := by
      have : Φ c1 = -1 := haN1
      have h2 : Φ.symm (Φ c1) = c1 := Φ.symm_apply_apply c1
      rw [this] at h2
      exact h2
    let negE : ℤ ≃+ ℤ :=
      { toFun := fun k : ℤ => -k
        invFun := fun k : ℤ => -k
        map_add' := fun a b => by simp [add_comm]
        left_inv := fun k => by simp
        right_inv := fun k => by simp }
    refine ⟨negE.trans Φ.symm, ?_⟩
    intro k
    show Φ.symm (-k) = k • c1
    have h4 : (-k : ℤ) = k • (-1 : ℤ) := by simp
    conv_lhs => rw [h4]
    rw [map_zsmul, hneg]
