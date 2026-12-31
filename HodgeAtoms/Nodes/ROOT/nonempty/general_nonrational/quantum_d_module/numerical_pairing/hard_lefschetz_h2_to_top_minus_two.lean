module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.coefficient_cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.ample_power_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.complexified_de_rham_wedge_power_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.kahler_de_rham_hard_lefschetz.complexified_de_rham_wedge_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.rational_singular_cup_bijective_of_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import HodgeAtoms.Nodes.«def».projective_variety

public section

open CategoryTheory AlgebraicGeometry Limits
open scoped Manifold TauCeti.ComplexManifold

attribute [local instance] MvPolynomial.gradedAlgebra

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees"]
theorem hardLefschetzAllDegrees
    (X : Scheme) [X.Over (Spec ↧ℂ)] [AlgebraicGeometry.IsIntegral X]
    [Smooth (X ↘ Spec ↧ℂ)] [IsGrothendieckProjective (X ↘ Spec ↧ℂ)]
    (N : ℕ) [SmoothOfRelativeDimension N (Over.mk (X ↘ Spec ↧ℂ)).hom]
    (hN : 2 ≤ N) :
    ∀ (A : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
      (hA : IsAmple X A),
    let Y : Over (Spec ↧ℂ) := Over.mk (X ↘ Spec ↧ℂ)
    letI : IsProper Y.hom := IsGrothendieckProjective.isProper (X ↘ Spec ↧ℂ)
    letI : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
    letI : CompactSpace (ComplexPoint Y) := proper_analytic_points_compact Y
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let T : TopCat := TopCat.of (ComplexPoint Y)
    let ω : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom
          (algebraicLineBundleFirstChernClass Y N A))
    let ωpow : (k : ℕ) →
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k) :=
      (singularCohomologyCupPower T ω).1
    ∀ (k : ℤ) (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ)),
      Function.Bijective
        (fun a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
            (N - k.toNat) =>
          T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ _).hom
            (2 * k.toNat) (N - k.toNat) (N + k.toNat)
            (by
              have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
              omega)
            (ωpow k.toNat) a) := by
  intro A hA Y T ω ωpow k hk0 hkN
  let n := k.toNat
  have hn : n ≤ N := by dsimp only [n]; omega
  have hd : 2 * n + (N - n) = N + n := by omega
  let _ : IsProper Y.hom := IsGrothendieckProjective.isProper (X ↘ Spec ↧ℂ)
  let _ : Smooth Y.hom := inferInstanceAs (Smooth (X ↘ Spec ↧ℂ))
  let _ : AlgebraicGeometry.IsIntegral Y.left := inferInstanceAs (AlgebraicGeometry.IsIntegral X)
  let _ : SmoothOfRelativeDimension N Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension N (Over.mk (X ↘ Spec ↧ℂ)).hom)
  let hprojective : IsProjective Y.hom := by
    obtain ⟨_, d, _, j, hj, hbase, _⟩ := binaryFormAmplePowerEmbedding Y.hom A hA
    let e := standardProjectiveComparison d
    have he : e.hom ≫ ProjectiveSpace.toBase (Fin (d + 1)) (Spec ↧ℂ) =
        (standardProjectiveO1 d).1.hom := by
      have he' : e.hom ≫ ProjectiveSpace.toBase (Fin (d + 1)) (Spec ↧ℂ) =
          Proj.projToSpec (Fin (d + 1)) ℂ := by
        dsimp only [e]
        rw [standardProjectiveComparison.eq_def]
        exact IsPullback.isoPullback_hom_fst _
      exact he'.trans (standardProjectiveO1_hom_eq_projToSpec d).symm
    exact ⟨⟨{ ambientDimension := d
              immersion := j ≫ e.hom
              isClosedImmersion := inferInstance
              immersion_toBase := by rw [Category.assoc, he, hbase] }⟩⟩
  let _ : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
  let _ : CompactSpace (ComplexPoint Y) := proper_analytic_points_compact Y
  let _ : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  let _ : ConnectedSpace (ComplexPoint Y) := complexPoint_connectedSpace Y
  have hfin := finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y
  refine rationalSingularCup_bijective_of_complex T hfin (2 * n) (N - n) (N + n) hd (ωpow n) ?_
  let ωC := rationalToComplexCohomology T 2 ω
  have hpow : rationalToComplexCohomology T (2 * n) (ωpow n) =
      (singularCohomologyCupPower T ωC).1 n := by
    dsimp only [ωC]
    rw [rationalToComplexCohomology_apply, rationalToComplexCohomology_apply]
    exact coefficient_cup_power T ω n
  rw [hpow]
  have hY : «def.projective_variety» Y.left Y.hom := by
    rw [«def.projective_variety».eq_def]
    exact ⟨inferInstance, hprojective⟩
  let _ : IsManifold 𝓘(ℝ, Fin N → ℂ) ((⊤ : ENat) : WithTop ENat) (ComplexPoint Y) :=
    (underlyingRealTangent N (Module.finrank_fin_fun ℂ) (ComplexPoint Y)).2.1
  let _ : IsManifold 𝓘(ℝ, Fin N → ℂ) 2 (ComplexPoint Y) :=
    IsManifold.of_le (m := 2) (n := ((⊤ : ENat) : WithTop ENat)) (by norm_num)
  obtain ⟨m, σ, hσ, hm, η, hη, hηcl⟩ := ample_class_kahler_representative Y N hN hY A hA
  let I := 𝓘(ℝ, Fin N → ℂ)
  let cmp := complexDeRhamComparison I (ComplexPoint Y)
  let σ' : TauCeti.closedForms I (ComplexPoint Y) 2 :=
    ⟨σ, (TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero (I := I) σ).2
      ((TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero σ).1 hσ.isClosed)⟩
  let a := TauCeti.deRhamCohomology.mk I 2 σ'
  have hσcl : cmp 2 (TauCeti.complexDeRhamCohomology.ofReal I 2 a) = (m : ℂ) • ωC := by
    have hξη : TauCeti.closedForms.ofReal I σ' = η := by
      apply Subtype.ext
      rw [TauCeti.closedForms.coe_ofReal]
      exact Subtype.ext hη.symm
    have hcci : complexCoefficientImage Y N A = ωC := by
      dsimp only [ωC]
      rw [complexCoefficientImage.eq_def, rationalToComplexCohomology.eq_def]
      exact Eq.refl _
    rw [deRhamClass_fst_eq_deRhamClassMap, deRhamClassMap_eq, hcci] at hηcl
    dsimp only [a]
    rw [TauCeti.complexDeRhamCohomology.ofReal_mk, hξη]
    exact hηcl
  have hscale (j : ℕ) :
      (singularCohomologyCupPower T ((m : ℂ) • ωC)).1 j =
        (m : ℂ) ^ j • (singularCohomologyCupPower T ωC).1 j := by
    induction j with
    | zero =>
      rw [(singularCohomologyCupPower T ((m : ℂ) • ωC)).2.1,
        (singularCohomologyCupPower T ωC).2.1, pow_zero, one_smul]
    | succ j ih =>
      rw [(singularCohomologyCupPower T ((m : ℂ) • ωC)).2.2.1,
        (singularCohomologyCupPower T ωC).2.2.1, ih, map_smul, map_smul,
        LinearMap.smul_apply, pow_succ', mul_smul]
  let C := T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
    (2 * n) (N - n) (N + n) hd ((singularCohomologyCupPower T ωC).1 n)
  let H := ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (N + n))
  let S := LinearEquiv.smulOfNeZero ℂ H ((m : ℂ) ^ n) (pow_ne_zero n (by exact_mod_cast hm))
  have hcmp := integrationComparison_bijective_degrees (E := Fin N → ℂ) (ComplexPoint Y)
  apply (Function.Bijective.of_comp_iff C (hcmp (N - n))).mp
  apply (Function.Bijective.of_comp_iff' S.bijective _).mp
  let R := LinearEquiv.cast (R := ℂ)
    (M := TauCeti.complexDeRhamCohomology I (ComplexPoint Y)) hd
  have hL : Function.Bijective (R.toLinearMap.comp
      (complexifiedDeRhamWedgePower 2 (N - n) a n)) :=
    kahlerDeRhamHardLefschetz N (Module.finrank_fin_fun ℂ) σ hσ hN n hn
  have hcomm : S ∘ (C ∘ cmp (N - n)) = cmp (N + n) ∘
      (R.toLinearMap.comp (complexifiedDeRhamWedgePower 2 (N - n) a n)) := by
    funext b
    have h := complexifiedDeRhamWedgePower_comparison (E := Fin N → ℂ)
      (ComplexPoint Y) (N - n) n (N + n) hd a b
    rw [hσcl, hscale, map_smul, LinearMap.smul_apply] at h
    exact h.symm
  change Function.Bijective (S ∘ (C ∘ cmp (N - n)))
  rw [hcomm]
  exact (hcmp (N + n)).comp hL

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two"]
theorem hardLefschetzH2ToTopMinusTwo
    (X : Scheme) [X.Over (Spec ↧ℂ)] [AlgebraicGeometry.IsIntegral X]
    [Smooth (X ↘ Spec ↧ℂ)] [IsGrothendieckProjective (X ↘ Spec ↧ℂ)]
    (N : ℕ) [SmoothOfRelativeDimension N (Over.mk (X ↘ Spec ↧ℂ)).hom]
    (hN : 2 ≤ N) :
    ∀ (A : TauCeti.AlgebraicGeometry.InvertibleSheaf X),
      IsAmple X A →
    let Y : Over (Spec ↧ℂ) := Over.mk (X ↘ Spec ↧ℂ)
    letI : IsProper Y.hom := IsGrothendieckProjective.isProper (X ↘ Spec ↧ℂ)
    letI : T2Space (ComplexPoint Y) := separated_analytic_points_t2 Y
    letI : CompactSpace (ComplexPoint Y) := proper_analytic_points_compact Y
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let T : TopCat := TopCat.of (ComplexPoint Y)
    let ω : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom
          (algebraicLineBundleFirstChernClass Y N A))
    let ωpow : (k : ℕ) →
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k) :=
      (singularCohomologyCupPower T ω).1
    Function.Bijective
      (fun a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 =>
        T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ _).hom
          (2 * (N - 2)) 2 (2 * N - 2) (by omega) (ωpow (N - 2)) a) := by
  intro A hA Y T ω ωpow
  have hall := hardLefschetzAllDegrees X N hN A hA ((N - 2 : ℕ) : ℤ) (Int.natCast_nonneg _)
    (by omega)
  have hcast : ∀ (p₁ p₂ q₁ q₂ : ℕ) (hp : p₁ = p₂) (hq : q₁ = q₂)
      (h1 : 2 * (N - 2) + p₁ = q₁) (h2 : 2 * (N - 2) + p₂ = q₂),
      Function.Bijective
        (fun a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p₁ =>
          T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ _).hom
            (2 * (N - 2)) p₁ q₁ h1 (ωpow (N - 2)) a) →
      Function.Bijective
        (fun a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p₂ =>
          T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ _).hom
            (2 * (N - 2)) p₂ q₂ h2 (ωpow (N - 2)) a) := by
    rintro p _ q _ rfl rfl h1 h2 hbij
    exact hbij
  exact hcast (N - (N - 2)) 2 (N + (N - 2)) (2 * N - 2) (by omega) (by omega) (by omega)
    (by omega) hall

end HodgeAtoms
