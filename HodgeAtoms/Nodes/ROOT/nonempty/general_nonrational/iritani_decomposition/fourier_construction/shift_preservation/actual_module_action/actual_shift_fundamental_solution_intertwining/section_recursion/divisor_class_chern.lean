module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.rational_cap_two
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.three_point_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_divisor_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.rational_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
local notation "ch[" Y "]" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y))))
local notation "H[" T "," n "]" => ↥((T : TopCat.{0}).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)

/-- Evaluating the product of the rational image of an integral class `c` of degree two with `b` on a homology class
is evaluating `b` on its cap product with `c`. -/
theorem mixedKroneckerPairing_cup_rationalCapTwo (X : TopCat.{0}) (m : ℕ) (c : Cohomology ℤ X 2)
    (b : H[X, 2 * m]) (z : Homology ℚ X (2 * (m + 1))) :
    mixedKroneckerPairing ℚ X (2 * (m + 1))
        (X.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom 2 (2 * m) (2 * (m + 1)) (by omega)
          ((integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom c)) b) z =
      mixedKroneckerPairing ℚ X (2 * m) b (rationalCapTwo X m c z) := by
  rw [mixedKroneckerPairing_rat_apply, mixedKroneckerPairing_rat_apply, rationalCapTwo_apply]
  exact (congrArg (fun k => k.hom z) (TopCat.singularCap_comp_singularKronecker X ℚ
    (λ_ (ModuleCat.of ℚ ℚ)).inv 2 (2 * m) (2 * (m + 1)) (by omega)
    ((integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom c)) b)).symm

/-- Evaluation of a rational class does not change under extension of coefficients. -/
theorem mixedKroneckerPairing_rationalToComplex (T : TopCat.{0}) (n : ℕ) (x : H[T, n]) (z : Homology ℚ T n) :
    mixedKroneckerPairing ℂ T n (rationalToComplexCohomology T n x) z =
      algebraMap ℚ ℂ (mixedKroneckerPairing ℚ T n x z) := by
  rw [mixedKroneckerPairing_rat_apply]
  exact ChernPairing.changeQC_mixedKronecker T n x z

/-- Extension of coefficients takes products to products. -/
theorem rationalToComplexCohomology_singularCup (T : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (a : H[T, p]) (b : H[T, q]) :
    rationalToComplexCohomology T n (T.singularCup ℚ (λ_ _).inv (λ_ _).hom p q n h a b) =
      T.singularCup ℂ (λ_ _).inv (λ_ _).hom p q n h (rationalToComplexCohomology T p a)
        (rationalToComplexCohomology T q b) := by
  subst h
  have h := (rationalToComplex_pullback_cup_unit (𝟙 T)).2.1 p q a b
  simp only [rationalToComplexCohomology_apply]
  change @Eq (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)) _ _ at h
  exact h

/-- The pairing of `1` with a top class is its integral. -/
theorem tauCetiPoincarePairing_one_of_top (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left]
    (x : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * N)) :
    tauCetiPoincarePairing N Y (1 : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) (DirectSum.of _ (2 * N) x) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) (2 * N) x (rationalFundamentalClass N Y) := by
  refine (tauCetiPoincarePairing_apply N Y _ _).trans ?_
  refine Eq.trans ?_ (integration_lof_complexBettiCompare N Y x)
  refine congrArg (integration N Y) ((congrArg _ (one_mul _)).trans ?_)
  exact DirectSum.lmap_lof _ _ _

/-- The class `u` of a smooth divisor `D` of `Q` is determined by the integrals of its products: a rational class `v`
of degree two for which the integral of `v x` over `Q` is the value of `x` on the image of the fundamental class of
`D`, for all rational `x`, is `u`. -/
theorem rational_divisorClass_eq (Q D : SmoothProjectiveComplexVariety)
    (i : D.over ⟶ Q.over) (k : ℕ) [SmoothOfRelativeDimension k D.over.hom]
    [SmoothOfRelativeDimension (k + 1) Q.over.hom]
    (u v : H[TopCat.of (ComplexPoint Q.over), 2])
    (hu : ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![ch[Q] (DirectSum.of _ 2 u), y, 1] =
        complexDescendantCorrelator D 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom y, 1, 1])
    (hv : ∀ x : H[TopCat.of (ComplexPoint Q.over), 2 * k],
      mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint Q.over)) (2 * (k + 1))
          ((TopCat.of (ComplexPoint Q.over)).singularCup ℚ (λ_ _).inv (λ_ _).hom 2 (2 * k) (2 * (k + 1)) (by omega) v x)
          (rationalFundamentalClass (k + 1) Q.over) =
        mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint Q.over)) (2 * k) x
          (homologyMap ℚ (2 * k) (complexAnalytification.map i) (rationalFundamentalClass k D.over))) :
    u = v := by
  have : SmoothOfRelativeDimension k D.structureMap := ‹SmoothOfRelativeDimension k D.over.hom›
  have : SmoothOfRelativeDimension (k + 1) Q.structureMap := ‹SmoothOfRelativeDimension (k + 1) Q.over.hom›
  let f : TopCat.of (ComplexPoint D.over) ⟶ TopCat.of (ComplexPoint Q.over) :=
    TopCat.ofHom (complexAnalytification.map i).hom
  have key : tauCetiPoincarePairing (k + 1) Q.over (ch[Q] (DirectSum.of _ 2 v)) =
      (tauCetiPoincarePairing k D.over 1).comp
        (ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom).toLinearMap := by
    refine DirectSum.linearMap_ext ℂ fun j => ?_
    refine LinearMap.ext_on (smoothProjective_rationalToComplex_span_eq_top Q j) ?_
    rintro _ ⟨x, rfl⟩
    have h1 : ch[Q] (DirectSum.of _ 2 v) = DirectSum.of _ 2 (rationalToComplexCohomology _ 2 v) :=
      DirectSum.map_of _ _ _
    change tauCetiPoincarePairing (k + 1) Q.over (ch[Q] (DirectSum.of _ 2 v))
        (DirectSum.of _ j (rationalToComplexCohomology _ j x)) =
      tauCetiPoincarePairing k D.over 1 (ordinaryCohomologyPullback ℂ
        (complexAnalytification.map i).hom (DirectSum.of _ j (rationalToComplexCohomology _ j x)))
    rw [h1, ordinaryCohomologyPullback_of]
    by_cases hj : j = 2 * k
    · subst hj
      refine (tauCetiPoincarePairing_lof_lof (k + 1) Q.over 2 (2 * k) (by omega) _ _).trans
        (Eq.trans ?_ (tauCetiPoincarePairing_one_of_top k D.over _).symm)
      rw [← rationalToComplexCohomology_singularCup, mixedKroneckerPairing_rationalToComplex, hv x]
      exact (mixedKroneckerPairing_rationalToComplex _ (2 * k) x _).symm.trans
        (mixedKroneckerPairing_naturality ℂ f (2 * k) (rationalToComplexCohomology _ (2 * k) x) _).symm
    · refine (tauCetiPoincarePairing_of_of_eq_zero (k + 1) Q.over 2 j (by omega) _ _).trans (Eq.symm ?_)
      rw [one_ordinaryCohomologyRing]
      exact tauCetiPoincarePairing_of_of_eq_zero k D.over 0 j (by omega) _ _
  have hch : ch[Q] (DirectSum.of _ 2 u) = ch[Q] (DirectSum.of _ 2 v) := by
    refine complexCorrelator_threePoint_injective Q _ _ fun y => (hu y).trans (Eq.symm ?_)
    refine (complexDescendantCorrelator_threePoint_one Q (k + 1) _ y).trans ?_
    refine (LinearMap.congr_fun key y).trans ?_
    refine Eq.trans ?_ (complexDescendantCorrelator_threePoint_one D k _ 1).symm
    exact tauCetiPoincarePairing_one_left k D.over _
  rw [DirectSum.map_of, DirectSum.map_of] at hch
  exact Stack.rationalToComplexCohomology_injective' _ 2 (DirectSum.of_injective 2 hch)

end HodgeAtoms
