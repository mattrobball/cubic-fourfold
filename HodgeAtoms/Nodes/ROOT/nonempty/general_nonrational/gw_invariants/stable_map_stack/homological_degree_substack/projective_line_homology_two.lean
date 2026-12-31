module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- The second integral homology of the complex projective line is infinite cyclic on its
complex-oriented fundamental class. -/
theorem projectiveLine_integralHomology_two_generator :
    letI : SmoothOfRelativeDimension 1 (P).hom := projective_space_smooth_relative_dimension 1
    letI : IsProjective (P).hom :=
      ⟨⟨{ ambientDimension := 1
          immersion := 𝟙 (P).left
          immersion_toBase := Category.id_comp _ }⟩⟩
    letI : ConnectedSpace (P).left := projective_line_connected
    (∀ u : IntegralSingularHomology 2 (TopCat.of (ComplexPoint P)),
        ∃ k : ℤ, u = k • (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2).symm
          (Classical.choose (integral_complex_fundamental_class 1 P))) ∧
      ∀ k : ℤ, k • (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2).symm
            (Classical.choose (integral_complex_fundamental_class 1 P)) =
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2).symm
            (Classical.choose (integral_complex_fundamental_class 1 P)) → k = 1 := by
  classical
  have : SmoothOfRelativeDimension 1 (P).hom := projective_space_smooth_relative_dimension 1
  have : IsProjective (P).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  have : ConnectedSpace (P).left := projective_line_connected
  haveI : AlgebraicGeometry.IsIntegral (P).left :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  obtain ⟨⟨hcompact, hconn, ht2, -, -⟩, -⟩ := analytic_manifold_orientation_fundamental_class 1 P
  haveI := hcompact
  haveI := hconn
  haveI := ht2
  obtain ⟨x⟩ : Nonempty (ComplexPoint P) := inferInstance
  have hφ : chartAt (Fin 1 → ℂ) x ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint P) :=
    IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ (chartAt (Fin 1 → ℂ) x).source := mem_chart_source _ x
  set c₁ : Homology ℤ (TopCat.of (ComplexPoint P)) 2 :=
    Classical.choose (integral_complex_fundamental_class 1 P) with hc₁
  have hproj : (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c₁ =
      chartLocalClass 1 (chartAt (Fin 1 → ℂ) x) x hx :=
    (Classical.choose_spec (integral_complex_fundamental_class 1 P)).1 x _ hφ hx
  have hbij := chartLocalClass_zsmul_bijective 1 (chartAt (Fin 1 → ℂ) x) x hx
  have hinj : Function.Injective (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom := by
    intro a b hab
    have hπ : ∀ z : Homology ℤ (TopCat.of (ComplexPoint P)) 2,
        ((pointComplementPair x).singularHomologyπ (ModuleCat.of ℤ ℤ) 2).hom z =
          (relativeHomologyTauCetiIso ℤ (pointComplementPair x) 2).hom.hom
            ((relativeHomologyProjection ℤ (pointComplementPair x) 2).hom z) := by
      intro z
      rw [← relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℤ (pointComplementPair x) 2]
      rfl
    have hfin : Module.finrank ℝ (Fin 1 → ℂ) = 2 := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex]
    apply TauCeti.singularHomologyToLocalHomology_injective (ModuleCat.of ℤ ℤ)
      (M := ComplexPoint P) (E := Fin 1 → ℂ) (n := 2) hfin x
    exact (TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ (ModuleCat.of ℤ ℤ) x a).trans
      (((hπ a).trans ((congrArg _ hab).trans (hπ b).symm)).trans
        (TauCeti.singularHomologyToLocalHomology_eq_singularHomologyπ (ModuleCat.of ℤ ℤ) x b).symm)
  have hzs : ∀ k : ℤ, (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom (k • c₁) =
      k • chartLocalClass 1 (chartAt (Fin 1 → ℂ) x) x hx := by
    intro k
    rw [← hproj]
    first
      | exact (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom.map_smul k c₁
      | exact map_zsmul (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom k c₁
      | exact map_intCast_smul (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom ℤ ℤ k c₁
  have hgen : ∀ v : Homology ℤ (TopCat.of (ComplexPoint P)) 2, ∃ k : ℤ, v = k • c₁ := by
    intro v
    obtain ⟨k, hk⟩ := hbij.2 ((relativeHomologyProjection ℤ (pointComplementPair x) 2).hom v)
    exact ⟨k, hinj (hk.symm.trans (hzs k).symm)⟩
  have hone : ∀ k : ℤ, k • c₁ = c₁ → k = 1 := by
    intro k hk
    apply hbij.1
    exact (hzs k).symm.trans ((congrArg _ hk).trans (hproj.trans (one_smul ℤ _).symm))
  refine ⟨fun u => ?_, fun k hk => hone k ?_⟩
  · obtain ⟨k, hk⟩ := hgen (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2 u)
    refine ⟨k, (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2).injective ?_⟩
    rw [map_zsmul, AddEquiv.apply_symm_apply]
    exact hk
  · have h := congrArg (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2) hk
    rw [map_zsmul, AddEquiv.apply_symm_apply] at h
    exact h
end HodgeAtoms
