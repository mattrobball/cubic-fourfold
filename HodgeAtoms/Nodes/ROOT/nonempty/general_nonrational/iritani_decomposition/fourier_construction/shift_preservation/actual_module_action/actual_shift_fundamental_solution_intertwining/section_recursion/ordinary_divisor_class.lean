module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.three_point_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.gysin_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.rational_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped TensorProduct Manifold ContDiff BigOperators Classical

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "ch[" Y "]" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y))))

/-- The class of a smooth divisor: a rational class of degree two whose integral against every class
is the integral over the divisor of the restriction. -/
@[blueprint "HodgeAtoms.exists_rational_divisorClass"]
theorem exists_rational_divisorClass (Q D : SmoothProjectiveComplexVariety)
    (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1) :
    ∃ u : (TopCat.of (ComplexPoint Q.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2,
      ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![ch[Q] (DirectSum.of _ 2 u), y, 1] =
        complexDescendantCorrelator D 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom y, 1, 1] := by
  let c := TopologicalSpace.dim D.over.left
  let n := TopologicalSpace.dim Q.over.left
  have hnc : n = c + 1 := dim
  have : SmoothOfRelativeDimension c D.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim D.over.left) D.over.hom)
  have : SmoothOfRelativeDimension c D.structureMap := this
  have : SmoothOfRelativeDimension n Q.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Q.over.left) Q.over.hom)
  have : SmoothOfRelativeDimension n Q.structureMap := this
  let hD := complexChartTauOrientation c (ComplexPoint D.over)
  let hQ := complexChartTauOrientation n (ComplexPoint Q.over)
  let _ : ChartedSpace (Fin (2 * c) → ℝ) (ComplexPoint D.over) := Classical.choose hD
  let _ : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint Q.over) := Classical.choose hQ
  let oD := Classical.choose (Classical.choose_spec hD)
  let oQ := Classical.choose (Classical.choose_spec hQ)
  let f : TopCat.of (ComplexPoint D.over) ⟶ TopCat.of (ComplexPoint Q.over) :=
    TopCat.ofHom (complexAnalytification.map i).hom
  let e : (TopCat.of (ComplexPoint D.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0 :=
    TopCat.singularCohomologyZeroOne (k := ℚ) (TopCat.of (ComplexPoint D.over))
  have hs : 0 + 2 * n = 2 + 2 * c := by omega
  let u := bettiOrientedGysinPushforward ℚ (2 * c) (2 * n) (ComplexPoint D.over)
    (ComplexPoint Q.over) oD oQ f 0 2 hs e
  refine ⟨u, fun y => ?_⟩
  have key : tauCetiPoincarePairing n Q.over (ch[Q] (DirectSum.of _ 2 u)) =
      (tauCetiPoincarePairing c D.over 1).comp
        (ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom).toLinearMap := by
    refine DirectSum.linearMap_ext ℂ fun j => ?_
    refine LinearMap.ext_on (smoothProjective_rationalToComplex_span_eq_top Q j) ?_
    rintro _ ⟨x, rfl⟩
    have h1 : ch[Q] (DirectSum.of _ 2 u) = DirectSum.of _ 2 (rationalToComplexCohomology _ 2 u) :=
      DirectSum.map_of _ _ _
    change tauCetiPoincarePairing n Q.over (ch[Q] (DirectSum.of _ 2 u))
        (DirectSum.of _ j (rationalToComplexCohomology _ j x)) =
      tauCetiPoincarePairing c D.over 1 (ordinaryCohomologyPullback ℂ
        (complexAnalytification.map i).hom (DirectSum.of _ j (rationalToComplexCohomology _ j x)))
    rw [h1, ordinaryCohomologyPullback_of, one_ordinaryCohomologyRing]
    by_cases hj : 2 + j = 2 * n
    · obtain rfl : j = 2 * c := by omega
      refine (tauCetiPoincarePairing_lof_lof n Q.over 2 (2 * c) hj _ _).trans
        (Eq.trans ?_ (tauCetiPoincarePairing_lof_lof c D.over 0 (2 * c) (by omega) _ _).symm)
      rw [rationalFundamentalClass_eq_coeff n Q.over, rationalFundamentalClass_eq_coeff c D.over]
      have h2 := complexOrientedGysinPushforwardNat_pairing (2 * c) (2 * n) (ComplexPoint D.over)
        (ComplexPoint Q.over) oD oQ f 0 2 hs (Nat.zero_le _) e x
      refine h2.trans ?_
      exact congrArg₂ (fun a b => mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint D.over)) (2 * c)
        ((TopCat.of (ComplexPoint D.over)).singularCup ℂ (λ_ _).inv (λ_ _).hom 0 (2 * c) (2 * c)
          (Nat.zero_add _) a b) (coefficientFundamentalClass ℚ (2 * c) (ComplexPoint D.over) oD))
        (Stack.rationalToComplexCohomology_zero_one' _)
        (rationalToComplexCohomology_naturality f (2 * c) x).symm
    · refine (tauCetiPoincarePairing_of_of_eq_zero n Q.over 2 j hj _ _).trans (Eq.symm ?_)
      exact tauCetiPoincarePairing_of_of_eq_zero c D.over 0 j (by omega) _ _
  refine (complexDescendantCorrelator_threePoint_one Q n _ y).trans ?_
  refine (LinearMap.congr_fun key y).trans ?_
  refine Eq.trans ?_ (complexDescendantCorrelator_threePoint_one D c _ 1).symm
  exact tauCetiPoincarePairing_one_left c D.over _

/-- The three-point invariants in class zero with one insertion `1` separate classes. -/
theorem complexCorrelator_threePoint_injective (Q : SmoothProjectiveComplexVariety)
    (η η' : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ)
    (h : ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![η, y, 1] =
        complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![η', y, 1]) : η = η' := by
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Q.over.left) Q.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Q.over.left) Q.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Q.over.left) Q.structureMap := this
  refine sub_eq_zero.1 ((ordinaryPoincarePairing_nondegenerate Q).1 _ fun y => ?_)
  have h' := h y
  rw [complexDescendantCorrelator_threePoint_one Q (TopologicalSpace.dim Q.over.left),
    complexDescendantCorrelator_threePoint_one Q (TopologicalSpace.dim Q.over.left)] at h'
  rw [map_sub, LinearMap.sub_apply, ordinaryPoincarePairing_eq_tauCeti,
    ordinaryPoincarePairing_eq_tauCeti]
  exact sub_eq_zero.2 h'

end HodgeAtoms
