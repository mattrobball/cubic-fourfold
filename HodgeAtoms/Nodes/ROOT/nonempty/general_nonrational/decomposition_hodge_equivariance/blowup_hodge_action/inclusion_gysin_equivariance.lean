module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Geometry.Manifold.ContMDiff.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.concept.poincare_dual.child2
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
import HodgeAtoms.Nodes.def.concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_piece_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_total_preserves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegrationOldEqNew
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_type_of_pairing_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.direct_sum
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
import Mathlib.LinearAlgebra.DirectSum.Finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.graded_pairing_mem_of_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance MonoidalCategory
open scoped DirectSum TensorProduct Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The rational fundamental class of a smooth connected projective complex variety agrees with the
rational coefficient fundamental class of the orientation chosen by `complexChartTauOrientation`. -/
theorem rationalFundamentalClass_eq_coeff
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left] :
    let hC := complexChartTauOrientation N (ComplexPoint Y)
    letI : ChartedSpace (Fin (2 * N) → ℝ) (ComplexPoint Y) := Classical.choose hC
    rationalFundamentalClass N Y =
      coefficientFundamentalClass ℚ (2 * N) (ComplexPoint Y)
        (Classical.choose (Classical.choose_spec hC)) := by
  intro hC
  letI : ChartedSpace (Fin (2 * N) → ℝ) (ComplexPoint Y) := Classical.choose hC
  let o := Classical.choose (Classical.choose_spec hC)
  have hZ : Classical.choose (integral_complex_fundamental_class N Y).exists =
      (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) (2 * N)).hom
        (o.fundamentalClass (Module.finrank_fin_fun ℝ)) :=
    (integral_complex_fundamental_class N Y).unique
      (Classical.choose_spec (integral_complex_fundamental_class N Y).exists)
      (Classical.choose_spec (Classical.choose_spec hC))
  rw [rationalFundamentalClass, hZ, coefficientFundamentalClass_value]

/-- The rational fundamental class of a smooth connected projective complex variety agrees with the
rational coefficient fundamental class of the sealed orientation `complexChartTauOrientationData`. -/
theorem rationalFundamentalClass_eq_coeff_sealed
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left] :
    letI : ChartedSpace (Fin (2 * N) → ℝ) (ComplexPoint Y) :=
      complexChartRealCharts N (ComplexPoint Y)
    rationalFundamentalClass N Y =
      coefficientFundamentalClass ℚ (2 * N) (ComplexPoint Y)
        (complexChartTauOrientationData N (ComplexPoint Y)) := by
  letI : ChartedSpace (Fin (2 * N) → ℝ) (ComplexPoint Y) :=
    complexChartRealCharts N (ComplexPoint Y)
  have hZ : Classical.choose (integral_complex_fundamental_class N Y).exists =
      (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) (2 * N)).hom
        ((complexChartTauOrientationData N (ComplexPoint Y)).fundamentalClass
          (Module.finrank_fin_fun ℝ)) :=
    (integral_complex_fundamental_class N Y).unique
      (Classical.choose_spec (integral_complex_fundamental_class N Y).exists)
      (complexChartTauOrientationData_spec N (ComplexPoint Y))
  rw [rationalFundamentalClass, hZ, coefficientFundamentalClass_value]

/-- Rational Poincaré pairing adjunction for the oriented Gysin pushforward on homogeneous
classes of arbitrary degrees. -/
private theorem rationalPoincarePairing_gysin_adjunction
    {X Z : Over (Spec (CommRingCat.of ℂ))} (ι : Z ⟶ X)
    [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Z.left] [IsProjective Z.hom]
    (d r : ℕ) (hrel : r ≤ d)
    [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d - r) Z.hom]
    (k : ℕ) (α : Cohomology ℚ (TopCat.of (ComplexPoint Z)) k)
    (v : DirectSum ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint X)) j)) :
    let TX : TopCat := TopCat.of (ComplexPoint X)
    let TZ : TopCat := TopCat.of (ComplexPoint Z)
    let nY : ℕ := 2 * d
    let nZ : ℕ := 2 * (d - r)
    let hCX := complexChartTauOrientation d (ComplexPoint X)
    let hCZ := complexChartTauOrientation (d - r) (ComplexPoint Z)
    letI : ChartedSpace (Fin nY → ℝ) (ComplexPoint X) := Classical.choose hCX
    letI : ChartedSpace (Fin nZ → ℝ) (ComplexPoint Z) := Classical.choose hCZ
    let oX := Classical.choose (Classical.choose_spec hCX)
    let oZ := Classical.choose (Classical.choose_spec hCZ)
    let ιTop : TZ ⟶ TX := TopCat.ofHom (Point.continuousMap ι)
    let hshift : k + nY = (k + 2 * r) + nZ := by dsimp [nY, nZ]; omega
    let gysin := complexOrientedGysinPushforwardNat ℚ nZ nY (ComplexPoint Z) (ComplexPoint X)
      oZ oX ιTop k (k + 2 * r) hshift
    let cX := DirectSum.congrLinearEquiv (fun j => (cochainModelComparison ℚ TX j).toLinearEquiv)
    let cZ := DirectSum.congrLinearEquiv (fun j => (cochainModelComparison ℚ TZ j).toLinearEquiv)
    let pull : DirectSum ℕ (fun j => Cohomology ℚ TX j) →ₗ[ℚ]
        DirectSum ℕ (fun j => Cohomology ℚ TZ j) :=
      DirectSum.lmap (fun j => cohomologyMap ℚ j ιTop)
    rationalIntegration d X (cX.symm (cX (DirectSum.of _ (k + 2 * r) (gysin α)) * cX v)) =
      rationalIntegration (d - r) Z (cZ.symm (cZ (DirectSum.of _ k α) * cZ (pull v))) := by
  intro TX TZ nY nZ hCX hCZ oX oZ ιTop hshift gysin cX cZ pull
  letI : ChartedSpace (Fin nY → ℝ) (ComplexPoint X) := Classical.choose hCX
  letI : ChartedSpace (Fin nZ → ℝ) (ComplexPoint Z) := Classical.choose hCZ
  let HQX : ℕ → Type := fun j => TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j
  let HQZ : ℕ → Type := fun j => TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j
  have hEvalCup : ∀ (T : TopCat.{0}) (p q : ℕ)
      (a : Cohomology ℚ T p) (b : Cohomology ℚ T q) (z : Homology ℚ T (p + q)),
      cohomologyEquivDualHomology ℚ T (p + q)
          ((cochainModelComparison ℚ T (p + q)).inv
            (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
              p q (p + q) rfl
              ((cochainModelComparison ℚ T p).hom a)
              ((cochainModelComparison ℚ T q).hom b))) z =
        cohomologyEquivDualHomology ℚ T q b (standardCapCohomologyLinear ℚ T p q a z) := by
    intro T p q a b z
    rw [rationalHodgeTauCetiKroneckerComparison T (p + q)]
    have hinv : (cochainModelComparison ℚ T (p + q)).hom
        ((cochainModelComparison ℚ T (p + q)).inv
          (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            p q (p + q) rfl
            ((cochainModelComparison ℚ T p).hom a)
            ((cochainModelComparison ℚ T q).hom b))) =
        T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          p q (p + q) rfl
          ((cochainModelComparison ℚ T p).hom a)
          ((cochainModelComparison ℚ T q).hom b) := by
      rw [← ModuleCat.comp_apply, (cochainModelComparison ℚ T (p + q)).inv_hom_id]
      rfl
    rw [hinv, (canonical_cohomology_cap_evaluation_comparison ℚ T).2.2.2.2 p q _ _ z,
      singularCapCohomologyModelComparison_bettiHcCochainIso ℚ T p q _ z]
    have ha : ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) p).mapIso
        (bettiHcCochainIso ℚ T)).hom.hom ((cochainModelComparison ℚ T p).hom a) = a := by
      have h1 : (cochainModelComparison ℚ T p).hom a =
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) p).mapIso
            (bettiHcCochainIso ℚ T)).inv.hom a := by
        rw [cochainModelComparison_eq_homologyMapIso ℚ T p]; rfl
      rw [h1]
      exact (ConcreteCategory.congr_hom
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) p).mapIso
          (bettiHcCochainIso ℚ T)).inv_hom_id a).trans rfl
    rw [ha, ← rationalHodgeTauCetiKroneckerComparison T q b]
  have hPairCast : ∀ (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
      [SmoothOfRelativeDimension N Y.hom]
      [IsProjective Y.hom] [ConnectedSpace Y.left]
      (p q : ℕ) (hpq : p + q = 2 * N)
      (a : Cohomology ℚ (TopCat.of (ComplexPoint Y)) p)
      (b : Cohomology ℚ (TopCat.of (ComplexPoint Y)) q),
      let T := TopCat.of (ComplexPoint Y)
      let c := DirectSum.congrLinearEquiv (fun j => (cochainModelComparison ℚ T j).toLinearEquiv)
      let hC := complexChartTauOrientation N (ComplexPoint Y)
      letI : ChartedSpace (Fin (2 * N) → ℝ) (ComplexPoint Y) := Classical.choose hC
      let o := Classical.choose (Classical.choose_spec hC)
      rationalIntegration N Y (c.symm (c (DirectSum.of _ p a) * c (DirectSum.of _ q b))) =
        cohomologyEquivDualHomology ℚ T q b
          (capFundamentalClass ℚ (2 * N) (ComplexPoint Y) o p q hpq a) := by
    intro N Y _ _ _ p q hpq a b T c hC o
    letI : ChartedSpace (Fin (2 * N) → ℝ) (ComplexPoint Y) := Classical.choose hC
    have hmul : c (DirectSum.of _ p a) * c (DirectSum.of _ q b) =
        DirectSum.of (fun j => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j)
          (p + q)
          (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
            p q (p + q) rfl
            ((cochainModelComparison ℚ T p).hom a)
            ((cochainModelComparison ℚ T q).hom b)) := by
      have hc : ∀ (n : ℕ) (x : Cohomology ℚ T n),
          c (DirectSum.of (β := fun j => Cohomology ℚ T j) n x) =
            DirectSum.of (β := fun j => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j)
              n ((cochainModelComparison ℚ T n).hom x) :=
        fun n x => DirectSum.lmap_of (fun j => (cochainModelComparison ℚ T j).toLinearEquiv.toLinearMap) n x
      rw [hc p a, hc q b, DirectSum.of_mul_of]
      rfl
    have hsymm : ∀ (n : ℕ) (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n),
        c.symm (DirectSum.of (β := fun j => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j) n x) =
          DirectSum.of (β := fun j => Cohomology ℚ T j) n ((cochainModelComparison ℚ T n).inv x) :=
      fun n x => DirectSum.lmap_of
        (fun j => (cochainModelComparison ℚ T j).symm.toLinearEquiv.toLinearMap) n x
    rw [hmul, hsymm]
    have hdeg : ∀ (n : ℕ) (hn : n = 2 * N) (x : Cohomology ℚ T n),
        rationalIntegration N Y (DirectSum.of (β := fun j => Cohomology ℚ T j) n x) =
          cohomologyEquivDualHomology ℚ T n x
            (cast (congrArg (fun i => (Homology ℚ T i : Type)) hn.symm)
              (coefficientFundamentalClass ℚ (2 * N) (ComplexPoint Y) o)) := by
      rintro _ rfl x
      rw [rationalIntegration_degreeComponent N Y x, rationalFundamentalClass_eq_coeff N Y]
      rfl
    rw [hdeg (p + q) hpq, hEvalCup, capFundamentalClass_standard]
  have hPairOff : ∀ (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
      [SmoothOfRelativeDimension N Y.hom]
      [IsProjective Y.hom] [ConnectedSpace Y.left]
      (p q : ℕ) (hpq : p + q ≠ 2 * N)
      (a : Cohomology ℚ (TopCat.of (ComplexPoint Y)) p)
      (b : Cohomology ℚ (TopCat.of (ComplexPoint Y)) q),
      let T := TopCat.of (ComplexPoint Y)
      let c := DirectSum.congrLinearEquiv (fun j => (cochainModelComparison ℚ T j).toLinearEquiv)
      rationalIntegration N Y (c.symm (c (DirectSum.of _ p a) * c (DirectSum.of _ q b))) = 0 := by
    intro N Y _ _ _ p q hpq a b T c
    have hmul : c.symm (c (DirectSum.of _ p a) * c (DirectSum.of _ q b)) =
        DirectSum.of (β := fun j => Cohomology ℚ T j) (p + q)
          ((cochainModelComparison ℚ T (p + q)).inv
            (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
              p q (p + q) rfl
              ((cochainModelComparison ℚ T p).hom a)
              ((cochainModelComparison ℚ T q).hom b))) := by
      have hc : ∀ (n : ℕ) (x : Cohomology ℚ T n),
          c (DirectSum.of (β := fun j => Cohomology ℚ T j) n x) =
            DirectSum.of (β := fun j => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j)
              n ((cochainModelComparison ℚ T n).hom x) :=
        fun n x => DirectSum.lmap_of (fun j => (cochainModelComparison ℚ T j).toLinearEquiv.toLinearMap) n x
      rw [hc p a, hc q b, DirectSum.of_mul_of]
      exact DirectSum.lmap_of
        (fun j => (cochainModelComparison ℚ T j).symm.toLinearEquiv.toLinearMap) (p + q) _
    rw [hmul, rationalIntegration, LinearMap.comp_apply]
    have h0 : ∀ x : Cohomology ℚ T (p + q),
        DirectSum.component ℚ ℕ (fun j => Cohomology ℚ T j) (2 * N)
          (DirectSum.of (β := fun j => Cohomology ℚ T j) (p + q) x) = 0 := by
      intro x
      change DirectSum.component ℚ ℕ (fun j => Cohomology ℚ T j) (2 * N)
        (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ T j) (p + q) x) = 0
      rw [DirectSum.component.of]
      exact dite_eq_right_iff.2 (fun h => absurd h hpq)
    rw [h0, map_zero]
  induction v using DirectSum.induction_on with
  | zero => simp
  | add v₁ v₂ hv₁ hv₂ => simp only [map_add, mul_add, hv₁, hv₂]
  | of q β =>
    have hpull : pull (DirectSum.of _ q β) = DirectSum.of _ q (cohomologyMap ℚ q ιTop β) :=
      DirectSum.lmap_of (fun j => cohomologyMap ℚ j ιTop) q β
    rw [hpull]
    by_cases hkq : k + q = 2 * (d - r)
    · have hkqX : k + 2 * r + q = 2 * d := by omega
      rw [hPairCast d X (k + 2 * r) q hkqX (gysin α) β,
        hPairCast (d - r) Z k q hkq α (cohomologyMap ℚ q ιTop β)]
      have hkm : k ≤ nZ := by dsimp [nZ]; omega
      have hcap := complexOrientedGysinPushforwardNat_cap ℚ nZ nY (ComplexPoint Z) (ComplexPoint X)
        oZ oX ιTop k (k + 2 * r) hshift hkm α
      have hqeq : nZ - k = q := by dsimp [nZ]; omega
      have hcap' : capFundamentalClass ℚ (2 * d) (ComplexPoint X) oX (k + 2 * r) q hkqX (gysin α) =
          homologyMap ℚ q ιTop
            (capFundamentalClass ℚ (2 * (d - r)) (ComplexPoint Z) oZ k q hkq α) := by
        subst hqeq
        exact hcap
      rw [hcap', ← cohomologyEquivDualHomology_cohomologyMap]
    · have hkqX : k + 2 * r + q ≠ 2 * d := by omega
      rw [hPairOff d X (k + 2 * r) q hkqX, hPairOff (d - r) Z k q hkq]

end HodgeAtoms

end

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance MonoidalCategory
open scoped DirectSum TensorProduct Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Total Betti coefficient comparison equivalence from `ℂ ⊗[ℚ] H^*(Y(ℂ); ℚ)` to
`H^*(Y(ℂ); ℂ)` (in Tau Ceti's model). -/
def totalBettiCoeffEquiv
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    (ℂ ⊗[ℚ] DirectSum ℕ fun k =>
        (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) ≃ₗ[ℂ]
      DirectSum ℕ fun k =>
        (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
  (LinearEquiv.baseChange ℚ ℂ _ _
    (DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv).symm).trans
    ((smoothProjectiveTotalBettiCoefficientComparison Y).1.trans
      (DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv))

/-- Rational Poincaré pairing on the graded Tau Ceti rational singular cohomology ring. -/
def rationalTauCetiPoincarePairing
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left] :
    LinearMap.BilinForm ℚ (DirectSum ℕ fun k =>
      (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
  LinearMap.compr₂ (LinearMap.mul ℚ _)
    ((HodgeAtoms.rationalIntegration N Y).comp
      (DirectSum.congrLinearEquiv fun j =>
        (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) j).symm.toLinearEquiv).toLinearMap)

/-- Unfolding equation for `rationalTauCetiPoincarePairing`: the pairing of two classes is the
rational integral of their product, transported along the cochain model comparison. -/
theorem rationalTauCetiPoincarePairing_apply
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left]
    (x y : DirectSum ℕ fun k =>
      (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :
    rationalTauCetiPoincarePairing N Y x y =
      (HodgeAtoms.rationalIntegration N Y)
        ((DirectSum.congrLinearEquiv fun j =>
          (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) j).symm.toLinearEquiv).toLinearMap
          (x * y)) := by rfl

end HodgeAtoms

end

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance MonoidalCategory
open scoped DirectSum TensorProduct Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The Tau Ceti complex Poincaré pairing on the total Betti coefficient comparison agrees with
the base change of the rational Poincaré pairing, and `totalBettiCoeffEquiv` preserves degrees. -/
theorem tauCetiPoincarePairing_comp_coeffComparison
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left] :
    (∀ (k : ℕ) (η : ℂ ⊗[ℚ] (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k),
      ∃ γ : (TopCat.of (ComplexPoint Y)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k,
        totalBettiCoeffEquiv Y ((DirectSum.lof ℚ ℕ _ k).baseChange ℂ η) =
          DirectSum.lof ℂ ℕ _ k γ) ∧
    (∀ (u v : ℂ ⊗[ℚ] DirectSum ℕ fun k =>
        (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k),
      tauCetiPoincarePairing N Y (totalBettiCoeffEquiv Y u) (totalBettiCoeffEquiv Y v) =
        LinearMap.BilinForm.baseChange ℂ (rationalTauCetiPoincarePairing N Y) u v) := by
  let X := ComplexPoint Y
  let T : TopCat.{0} := TopCat.of X
  let HQ : ℕ → Type := fun k => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
  let HC : ℕ → Type := fun k => T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  let HQ_ulift : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
  let HC_ulift : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
  let H := DirectSum ℕ HQ
  let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H :=
    DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
  let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
    DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
  let eHC : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC := totalBettiCoeffEquiv Y
  let B_Q : LinearMap.BilinForm ℚ H := rationalTauCetiPoincarePairing N Y
  have hstep1 : ∀ (k : ℕ) (y : HQ k),
      eHC ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y) = DirectSum.of HC k
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y))) := by
    intro k y
    have h2 : eULQ.symm (DirectSum.of HQ k y) = DirectSum.of HQ_ulift k
        ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y) :=
      DirectSum.lmap_of
        (fun i => ((actualComplexPointSingularCohomologyULiftIso Y ℚ i).toLinearEquiv.symm).toLinearMap)
        k y
    have hbc : (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm)
          ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y) =
        (1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ_ulift k
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y) := by
      rw [LinearEquiv.baseChange_tmul, h2]
    have hdata := (smoothProjectiveTotalBettiCoefficientComparison Y).2 1
      (DirectSum.of HQ_ulift k
        ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y))
    letI : ∀ n, Module ℚ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)) :=
      fun n => Module.compHom _ (algebraMap ℚ ℂ)
    rw [one_smul, DirectSum.lmap_of] at hdata
    show eULC ((smoothProjectiveTotalBettiCoefficientComparison Y).1
        ((LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm)
          ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y))) = _
    rw [hbc]
    exact (congrArg eULC hdata).trans
      (DirectSum.lmap_of
        (fun i => ((actualComplexPointSingularCohomologyULiftIso Y ℂ i).toLinearEquiv).toLinearMap)
        k _)
  constructor
  · intro k η
    induction η using TensorProduct.inductionOn with
    | add η₁ η₂ h₁ h₂ =>
      obtain ⟨γ₁, hγ₁⟩ := h₁
      obtain ⟨γ₂, hγ₂⟩ := h₂
      exact ⟨γ₁ + γ₂, by simp only [map_add, hγ₁, hγ₂]⟩
    | tmul z y =>
      refine ⟨z • ((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y))), ?_⟩
      rw [LinearMap.baseChange_tmul]
      have hz : (z ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ HQ k y : ℂ ⊗[ℚ] H) =
          z • ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, DirectSum.lof_eq_of ℚ]
      rw [hz, map_smul, hstep1]
      exact (map_smul (DirectSum.lof ℂ ℕ HC k) z _).symm
  · let Bx := Classical.choose (poincare_pairing N Y)
    let e_C : ∀ j, ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) j).obj (Opposite.op T) : ModuleCat ℂ) ≃ₗ[ℂ] Cohomology ℂ T j :=
      fun j => ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
    let f : ∀ k, HQ k →+ Cohomology ℂ T k := fun k =>
      ((e_C k).toAddEquiv.toAddMonoidHom).comp
        (((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv.toAddEquiv.toAddMonoidHom).comp
          (((rationalToComplexBettiCoefficients T).1.2.1 k).hom.toAddMonoidHom.comp
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm.toAddEquiv.toAddMonoidHom)))
    let j_QC : H →+ DirectSum ℕ (fun k => Cohomology ℂ T k) := DirectSum.map f
    let E : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ (fun k => Cohomology ℂ T k) :=
      eHC.trans (DirectSum.congrLinearEquiv fun k => complexBettiCompare T k)
    have hcc : ∀ k, (@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1 =
        ((rationalToComplexBettiCoefficients T).1.2.1 k).hom := fun k =>
      congrArg Prod.fst (@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).2.1
    have htau : ∀ u v : DirectSum ℕ HC, tauCetiPoincarePairing N Y u v =
        Bx (DirectSum.lmap (fun k => (complexBettiCompare T k).toLinearMap) u)
          (DirectSum.lmap (fun k => (complexBettiCompare T k).toLinearMap) v) := by
      intro u v
      induction u using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | of p a =>
        induction v using DirectSum.induction_on with
        | zero => simp
        | add c d hc hd => simp [map_add, hc, hd]
        | of q b =>
          have hspec := (Classical.choose_spec (poincare_pairing N Y)).1 p q
            (complexBettiCompare T p a) (complexBettiCompare T q b)
          dsimp only at hspec
          rw [← complexBettiCompare_eq_choose T p, ← complexBettiCompare_eq_choose T q,
            ← complexBettiCompare_eq_choose T (p + q)] at hspec
          rw [tauCetiPoincarePairing_apply, DirectSum.of_mul_of, DirectSum.lmap_of,
            DirectSum.lmap_of, DirectSum.lmap_of]
          have hcup2 : T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
                (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
                (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b =
              T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
                (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
                (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl
                ((complexBettiCompare T p).symm (complexBettiCompare T p a))
                ((complexBettiCompare T q).symm (complexBettiCompare T q b)) := by
            rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
          change integration N Y (DirectSum.of _ (p + q)
              ((complexBettiCompare T (p + q))
                (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
                  (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
                  (P := ModuleCat.of ℂ ℂ) (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b))) = _
          exact (congrArg (integration N Y) (congrArg (DirectSum.of _ (p + q))
            (congrArg (complexBettiCompare T (p + q)) hcup2))).trans hspec.symm
    have hj : ∀ α : H, E ((1 : ℂ) ⊗ₜ[ℚ] α) = j_QC α := by
      intro α
      induction α using DirectSum.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | of k y =>
        calc E ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y)
            = DirectSum.of (fun k => Cohomology ℂ T k) k
                (complexBettiCompare T k
                  ((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
                    ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1
                      ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y)))) :=
              (congrArg (DirectSum.congrLinearEquiv fun k => complexBettiCompare T k)
                (hstep1 k y)).trans
                (DirectSum.lmap_of (fun i => (complexBettiCompare T i).toLinearMap) k _)
          _ = j_QC (DirectSum.of HQ k y) := by
              show _ = DirectSum.map f (DirectSum.of HQ k y)
              rw [DirectSum.map_of, hcc k, complexBettiCompare_eq_choose T k]
              rfl
    have hBE : ∀ x y : ℂ ⊗[ℚ] H, LinearMap.BilinForm.baseChange ℂ B_Q x y = Bx (E x) (E y) := by
      have hQ := (rational_complex_comparison N Y).2.2.2.2
      have htmul : ∀ (z : ℂ) (a : H), E (z ⊗ₜ[ℚ] a) = z • j_QC a := by
        intro z a
        have h : (z ⊗ₜ[ℚ] a : ℂ ⊗[ℚ] H) = z • ((1 : ℂ) ⊗ₜ[ℚ] a) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h, map_smul, hj]
      intro x y
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      | tmul z a =>
        induction y using TensorProduct.inductionOn with
        | add c d hc hd => simp only [map_add, hc, hd]
        | tmul w c =>
          have hq : Bx (j_QC a) (j_QC c) = algebraMap ℚ ℂ (B_Q a c) :=
            (hQ a c).trans (congrArg (algebraMap ℚ ℂ)
              (LinearMap.congr_fun (rationalIntegrationOldEqNew N Y) (a * c)).symm)
          rw [htmul, htmul, map_smul, map_smul, LinearMap.smul_apply, hq]
          change LinearMap.BilinForm.baseChange ℂ B_Q (z ⊗ₜ[ℚ] a) (w ⊗ₜ[ℚ] c) = _
          rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
          simp only [smul_eq_mul]
          ring
    intro u v
    exact (htau (eHC u) (eHC v)).trans (hBE u v).symm

/-- The total Betti coefficient comparison sends `1 ⊗ y`, for a rational class `y` in one degree,
to the coefficient extension of `y` into Tau Ceti complex cohomology. -/
theorem totalBettiCoeffEquiv_tmul_one
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (k : ℕ)
    (y : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :
    totalBettiCoeffEquiv Y ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of _ k y) =
      DirectSum.of _ k
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).symm.toLinearEquiv y))) := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint Y)
  let HQ : ℕ → Type := fun k => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
  let HC : ℕ → Type := fun k => T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  let HQ_ulift : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
  let HC_ulift : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
  let H := DirectSum ℕ HQ
  let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H :=
    DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
  let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
    DirectSum.congrLinearEquiv fun k =>
      (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
  let eHC : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC := totalBettiCoeffEquiv Y
  have h2 : (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm)
        ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y) =
      (1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ_ulift k
        ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y) := by
    rw [LinearEquiv.baseChange_tmul]
    congr 1
    exact DirectSum.lmap_of
      (fun i => ((actualComplexPointSingularCohomologyULiftIso Y ℚ i).toLinearEquiv.symm).toLinearMap)
      k y
  have hdata := (smoothProjectiveTotalBettiCoefficientComparison Y).2 1
    (DirectSum.of HQ_ulift k
      ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y))
  letI : ∀ n, Module ℚ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)) :=
    fun n => Module.compHom _ (algebraMap ℚ ℂ)
  rw [one_smul, DirectSum.lmap_of] at hdata
  show eULC ((smoothProjectiveTotalBettiCoefficientComparison Y).1
      ((LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm)
        ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y))) = _
  rw [h2]
  exact (congrArg eULC hdata).trans
    (DirectSum.lmap_of
      (fun i => ((actualComplexPointSingularCohomologyULiftIso Y ℂ i).toLinearEquiv).toLinearMap)
      k _)

/-- The complex Tau Ceti Poincare pairing of two coefficient-extended rational classes is the
complex image of the rational Tau Ceti Poincare pairing. -/
theorem tauCetiPoincarePairing_of_coeff
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (N : ℕ) [SmoothOfRelativeDimension N Y.hom]
    (p q : ℕ)
    (x : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
    (v : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q) :
    tauCetiPoincarePairing N Y
        (DirectSum.of _ p ((actualComplexPointSingularCohomologyULiftIso Y ℂ p).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance p).1.1
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ p).symm.toLinearEquiv x))))
        (DirectSum.of _ q ((actualComplexPointSingularCohomologyULiftIso Y ℂ q).toLinearEquiv
          ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance q).1.1
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ q).symm.toLinearEquiv v)))) =
      algebraMap ℚ ℂ (rationalTauCetiPoincarePairing N Y
        (DirectSum.of _ p x) (DirectSum.of _ q v)) := by
  rw [← totalBettiCoeffEquiv_tmul_one Y p x, ← totalBettiCoeffEquiv_tmul_one Y q v,
    (tauCetiPoincarePairing_comp_coeffComparison N Y).2
      ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of _ p x)
      ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of _ q v),
    LinearMap.BilinForm.baseChange_tmul]
  simp

/-- The base-changed cochain model comparison commutes with the degree-`m` direct-sum inclusion. -/
theorem cochainModelComparison_baseChange_lof
    (T : TopCat.{0}) (m : ℕ) (η : ℂ ⊗[ℚ] Cohomology ℚ T m) :
    LinearEquiv.baseChange ℚ ℂ _ _
        (DirectSum.congrLinearEquiv fun j => (cochainModelComparison ℚ T j).toLinearEquiv)
        ((DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ T j) m).baseChange ℂ η) =
      (DirectSum.lof ℚ ℕ
        (fun j => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j) m).baseChange ℂ
        (((cochainModelComparison ℚ T m).toLinearEquiv.toLinearMap).baseChange ℂ η) := by
  induction η using TensorProduct.inductionOn with
  | add η₁ η₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul z x =>
    rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]

/-- The canonical rational Hodge piece matches the analytic `deRhamClass` piece under the
cochain model comparison and `totalBettiCoeffEquiv`. -/
theorem canonicalPiece_map_eq_hodge_comap
    (N : ℕ) (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] (p q : ℤ) :
    ((canonicalRationalHodgeStructure Y).piece (p, q)).map
        (LinearEquiv.baseChange ℚ ℂ _ _
          (DirectSum.congrLinearEquiv fun k =>
            (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) k).toLinearEquiv)).toLinearMap =
      (if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ
            (fun k => (TopCat.of (ComplexPoint Y)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)
            (p.toNat + q.toNat))
      else ⊥).comap (totalBettiCoeffEquiv Y).toLinearMap :=
  canonicalRationalHodgeStructure_piece_map_eq N Y p q

/-- The rational Gysin pushforward shifts Hodge bidegrees by `(r, r)`. -/
theorem inclusionGysin_hodgeShift
    {X Z : Over (Spec (CommRingCat.of ℂ))} (ι : Z ⟶ X)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    (d r : ℕ) (hrel : r ≤ d)
    [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d - r) Z.hom]
    (k : ℕ) :
    let TX : TopCat := TopCat.of (ComplexPoint X)
    let TZ : TopCat := TopCat.of (ComplexPoint Z)
    let nY : ℕ := 2 * d
    let nZ : ℕ := 2 * (d - r)
    let chartX := Classical.choose (complexChartTauOrientation d (ComplexPoint X))
    let oX := Classical.choose (Classical.choose_spec (complexChartTauOrientation d (ComplexPoint X)))
    let chartZ := Classical.choose (complexChartTauOrientation (d - r) (ComplexPoint Z))
    let oZ := Classical.choose (Classical.choose_spec (complexChartTauOrientation (d - r) (ComplexPoint Z)))
    letI : ChartedSpace (Fin nY → ℝ) (ComplexPoint X) := chartX
    letI : ChartedSpace (Fin nZ → ℝ) (ComplexPoint Z) := chartZ
    let ιTop : TZ ⟶ TX := TopCat.ofHom (Point.continuousMap ι)
    let hshift : k + nY = (k + 2 * r) + nZ := by dsimp [nY, nZ]; omega
    let gysin : Cohomology ℚ TZ k →ₗ[ℚ] Cohomology ℚ TX (k + 2 * r) :=
      complexOrientedGysinPushforwardNat ℚ nZ nY (ComplexPoint Z) (ComplexPoint X)
        oZ oX ιTop k (k + 2 * r) hshift
    ∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ TZ k)),
      (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k).baseChange ℂ ξ ∈
          (smoothProjectiveBettiHodgeStructure Z).piece (a, b) →
        (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TX j : Type)) (k + 2 * r)).baseChange ℂ
          (gysin.baseChange ℂ ξ) ∈
          (smoothProjectiveBettiHodgeStructure X).piece (a + r, b + r) := by
  intro TX TZ nY nZ chartX oX chartZ oZ ιTop hshift gysin a b ξ hξ
  let : ChartedSpace (Fin nY → ℝ) (ComplexPoint X) := chartX
  let : ChartedSpace (Fin nZ → ℝ) (ComplexPoint Z) := chartZ
  by_cases hk : k ≤ nZ
  · let HQX : ℕ → Type := fun j => TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j
    let HCX : ℕ → Type := fun j => TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j
    let HQZ : ℕ → Type := fun j => TZ.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j
    let HCZ : ℕ → Type := fun j => TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j
    let cX := DirectSum.congrLinearEquiv fun j => (cochainModelComparison ℚ TX j).toLinearEquiv
    let cZ := DirectSum.congrLinearEquiv fun j => (cochainModelComparison ℚ TZ j).toLinearEquiv
    let compCX := LinearEquiv.baseChange ℚ ℂ _ _ cX
    let compCZ := LinearEquiv.baseChange ℚ ℂ _ _ cZ
    let bX := totalBettiCoeffEquiv X
    let bZ := totalBettiCoeffEquiv Z
    have ⟨hlofX, hpairX⟩ := tauCetiPoincarePairing_comp_coeffComparison d X
    have ⟨hlofZ, hpairZ⟩ := tauCetiPoincarePairing_comp_coeffComparison (d - r) Z
    obtain ⟨ξ_TC, hξ_TC⟩ := hlofZ k
      (((cochainModelComparison ℚ TZ k).toLinearEquiv.toLinearMap).baseChange ℂ ξ)
    rw [← cochainModelComparison_baseChange_lof TZ k ξ] at hξ_TC
    obtain ⟨α_TC, hα_TC⟩ := hlofX (k + 2 * r)
      (((cochainModelComparison ℚ TX (k + 2 * r)).toLinearEquiv.toLinearMap).baseChange ℂ
        (gysin.baseChange ℂ ξ))
    rw [← cochainModelComparison_baseChange_lof TX (k + 2 * r) (gysin.baseChange ℂ ξ)] at hα_TC
    have hξ_can : (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k).baseChange ℂ ξ ∈
        (canonicalRationalHodgeStructure Z).piece (a, b) := by
      rwa [smoothProjectiveBettiHodgeStructure_piece, componentwiseBettiIntegral] at hξ
    have hξ_hodge : DirectSum.lof ℂ ℕ HCZ k ξ_TC ∈
        (if 0 ≤ a ∧ 0 ≤ b then
          ((deRhamClass (E := Fin (d - r) → ℂ) (ComplexPoint Z)).2 a.toNat b.toNat).map
            (DirectSum.lof ℂ ℕ HCZ (a.toNat + b.toNat))
        else ⊥) := by
      have hm := Submodule.mem_map_of_mem (f := compCZ.toLinearMap) hξ_can
      rw [canonicalPiece_map_eq_hodge_comap (d - r) Z a b, Submodule.mem_comap] at hm
      exact hξ_TC ▸ hm
    have hlof_injZ : ∀ (η : ℂ ⊗[ℚ] Cohomology ℚ TZ k),
        (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k).baseChange ℂ η = 0 → η = 0 := by
      intro η h0
      have hproj := congrArg
        ((DirectSum.component ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k).baseChange ℂ) h0
      rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp] at hproj
      have hid : (DirectSum.component ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k).comp
          (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k) = LinearMap.id := by
        ext x; simp
      rwa [hid, LinearMap.baseChange_id, LinearMap.id_apply] at hproj
    by_cases hab0 : 0 ≤ a ∧ 0 ≤ b
    · obtain ⟨pa, rfl⟩ := Int.eq_ofNat_of_zero_le hab0.1
      obtain ⟨qb, rfl⟩ := Int.eq_ofNat_of_zero_le hab0.2
      rw [if_pos hab0, Int.toNat_natCast, Int.toNat_natCast] at hξ_hodge
      by_cases hpk : pa + qb = k
      · let V : SmoothProjectiveComplexVariety := ⟨X.left, X.hom⟩
        have hVdim : SmoothOfRelativeDimension d V.over.hom :=
          inferInstanceAs (SmoothOfRelativeDimension d X.hom)
        have ⟨hBX_nondeg, hBX_deg⟩ := gradedPoincarePairing_nondeg_and_deg V d
        have hBX_orth := hodge_component_pairing_orthogonality d X
        have hBZ_orth := hodge_component_pairing_orthogonality (d - r) Z
        have hembX := complexPoint_projective_embedding X d
        have hdm := hodgeDecompositionDirectSum (E := Fin d → ℂ) (ComplexPoint X) (k + 2 * r) hembX
        have hdc := hodgeDecompositionDirectSum (E := Fin d → ℂ) (ComplexPoint X)
          (2 * d - (k + 2 * r)) hembX
        have hpqr : (pa + r) + (qb + r) = k + 2 * r := by omega
        have hkmX : k + 2 * r ≤ 2 * d := by dsimp [nZ] at hk; omega
        have hAdjBase : ∀ (η : ℂ ⊗[ℚ] Cohomology ℚ TZ k) (w : ℂ ⊗[ℚ] DirectSum ℕ HQX),
            (rationalTauCetiPoincarePairing d X).baseChange ℂ
                (compCX ((DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TX j : Type))
                  (k + 2 * r)).baseChange ℂ (gysin.baseChange ℂ η))) w =
              (rationalTauCetiPoincarePairing (d - r) Z).baseChange ℂ
                (compCZ ((DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k).baseChange ℂ η))
                (compCZ ((DirectSum.lmap (fun j => cohomologyMap ℚ j ιTop)).baseChange ℂ
                  (compCX.symm w))) := by
          intro η w
          induction η using TensorProduct.inductionOn with
          | add η₁ η₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
          | tmul z₁ α =>
            induction w using TensorProduct.inductionOn with
            | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
            | tmul z₂ u =>
              have hadj : rationalTauCetiPoincarePairing d X
                  (cX (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TX j : Type))
                    (k + 2 * r) (gysin α))) u =
                  rationalTauCetiPoincarePairing (d - r) Z
                    (cZ (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k α))
                    (cZ (DirectSum.lmap (fun j => cohomologyMap ℚ j ιTop) (cX.symm u))) := by
                have h := rationalPoincarePairing_gysin_adjunction ι d r hrel k α (cX.symm u)
                dsimp only at h
                rw [cX.apply_symm_apply] at h
                exact h
              have hsymm : compCX.symm (z₂ ⊗ₜ[ℚ] u) = z₂ ⊗ₜ[ℚ] cX.symm u :=
                compCX.symm_apply_eq.2 (by simp [compCX])
              rw [hsymm]
              simp only [compCX, compCZ, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
                LinearMap.BilinForm.baseChange_tmul, hadj]
        have hAdjC : ∀ (w : ℂ ⊗[ℚ] DirectSum ℕ HQX),
            tauCetiPoincarePairing d X (DirectSum.lof ℂ ℕ HCX (k + 2 * r) α_TC) (bX w) =
              tauCetiPoincarePairing (d - r) Z (DirectSum.lof ℂ ℕ HCZ k ξ_TC)
                (bZ (compCZ ((DirectSum.lmap (fun j => cohomologyMap ℚ j ιTop)).baseChange ℂ
                  (compCX.symm w)))) := by
          intro w
          rw [← hα_TC, ← hξ_TC, hpairX, hpairZ]
          exact hAdjBase ξ w
        have hα_mem : α_TC ∈ hpqr ▸
            (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 (pa + r) (qb + r) := by
          refine gradedPairing_mem_of_orthogonality (K := ℂ) (H := HCX)
            (tauCetiPoincarePairing d X) d (pa + r) (qb + r) (k + 2 * r) hpqr hkmX
            (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2
            hBX_nondeg hBX_deg ?_ hdm hdc α_TC ?_
          · intro a₁ b₁ r₁ s₁ x₁ y₁ hx₁ hy₁ hne
            refine hBX_orth a₁ b₁ r₁ s₁ _ _ ?_ ?_ hne
            · dsimp only
              rw [if_pos ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩,
                Int.toNat_natCast, Int.toNat_natCast]
              exact Submodule.mem_map_of_mem hx₁
            · dsimp only
              rw [if_pos ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩,
                Int.toNat_natCast, Int.toNat_natCast]
              exact Submodule.mem_map_of_mem hy₁
          · intro r' s' hrs' hne y hy
            let w := bX.symm (DirectSum.lof ℂ ℕ HCX (r' + s') y)
            have hbw : bX w = DirectSum.lof ℂ ℕ HCX (r' + s') y := bX.apply_symm_apply _
            rw [← hbw, hAdjC w]
            have hw_hodge : w ∈ (if 0 ≤ (r' : ℤ) ∧ 0 ≤ (s' : ℤ) then
                ((deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2
                  (r' : ℤ).toNat (s' : ℤ).toNat).map
                  (DirectSum.lof ℂ ℕ HCX ((r' : ℤ).toNat + (s' : ℤ).toNat))
              else ⊥).comap bX.toLinearMap := by
              rw [Submodule.mem_comap]
              change bX w ∈ _
              rw [hbw, if_pos ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩,
                Int.toNat_natCast, Int.toNat_natCast]
              exact Submodule.mem_map_of_mem hy
            rw [← canonicalPiece_map_eq_hodge_comap d X r' s', Submodule.mem_map] at hw_hodge
            obtain ⟨y₀, hy₀, hy₀_eq⟩ := hw_hodge
            have hsymm_w : compCX.symm w = y₀ := by
              rw [← hy₀_eq]; exact compCX.symm_apply_apply y₀
            rw [hsymm_w]
            have hpull_mem := (centerPullbackHodgeMorphism ι).1 (r', s') ⟨y₀, hy₀, rfl⟩
            have hpull_hodge := Submodule.mem_map_of_mem (f := compCZ.toLinearMap) hpull_mem
            rw [canonicalPiece_map_eq_hodge_comap (d - r) Z r' s', Submodule.mem_comap] at hpull_hodge
            refine hBZ_orth pa qb r' s' _ _ ?_ hpull_hodge (by omega)
            dsimp only
            rw [if_pos ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩,
              Int.toNat_natCast, Int.toNat_natCast]
            exact hξ_hodge
        rw [smoothProjectiveBettiHodgeStructure_piece, componentwiseBettiIntegral]
        have hmem_map : compCX ((DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TX j : Type))
            (k + 2 * r)).baseChange ℂ (gysin.baseChange ℂ ξ)) ∈
            ((canonicalRationalHodgeStructure X).piece ((pa : ℤ) + r, (qb : ℤ) + r)).map
              compCX.toLinearMap := by
          rw [canonicalPiece_map_eq_hodge_comap d X ((pa : ℤ) + r) ((qb : ℤ) + r),
            Submodule.mem_comap]
          change bX (compCX _) ∈ _
          rw [hα_TC, if_pos ⟨by omega, by omega⟩]
          have hp_nat : ((pa : ℤ) + r).toNat = pa + r := by omega
          have hq_nat : ((qb : ℤ) + r).toNat = qb + r := by omega
          rw [hp_nat, hq_nat]
          refine Submodule.mem_map.2 ?_
          have hgen : ∀ (m' : ℕ) (hm' : pa + r + (qb + r) = m') (α' : HCX m'),
              α' ∈ hm' ▸ (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 (pa + r) (qb + r) →
              ∃ x ∈ (deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 (pa + r) (qb + r),
                DirectSum.lof ℂ ℕ HCX (pa + r + (qb + r)) x = DirectSum.lof ℂ ℕ HCX m' α' := by
            rintro _ rfl α' hα'
            exact ⟨α', hα', rfl⟩
          exact hgen (k + 2 * r) hpqr α_TC hα_mem
        obtain ⟨u, hu, hu_eq⟩ := Submodule.mem_map.1 hmem_map
        rwa [compCX.injective hu_eq] at hu
      · obtain ⟨η, _, hη⟩ := Submodule.mem_map.1 hξ_hodge
        have hcomp := congrArg (DirectSum.component ℂ ℕ HCZ k) hη
        rw [DirectSum.component.lof_self, DirectSum.component.of, dite_eq_right_iff.2 (fun h => absurd h hpk)] at hcomp
        have hξ0 : ξ = 0 := hlof_injZ ξ (by
          apply compCZ.injective; apply bZ.injective
          rw [map_zero, map_zero, hξ_TC, ← hcomp, map_zero])
        rw [hξ0, map_zero, map_zero]
        exact Submodule.zero_mem _
    · rw [if_neg hab0, Submodule.mem_bot] at hξ_hodge
      have hξ0 : ξ = 0 := hlof_injZ ξ (by
        apply compCZ.injective; apply bZ.injective
        rwa [map_zero, map_zero, hξ_TC])
      rw [hξ0, map_zero, map_zero]
      exact Submodule.zero_mem _
  · have hg0 : gysin = 0 := by
      dsimp only [gysin, complexOrientedGysinPushforwardNat]
      exact dif_neg hk
    rw [hg0]
    simp [Submodule.zero_mem]

/-- Pullback along a closed immersion of smooth projective complex varieties identifies Hodge
bidegrees, and the rational Gysin pushforward raises both Hodge indices by the codimension. Hence
pullback is a morphism of rational Hodge structures of equal weight, and Gysin is a morphism of
rational Hodge structures from the Tate twist by `-r`. In the Tate-orbit category `C`, both are
morphisms (pullback directly, Gysin through the twist). -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance"]
theorem inclusionGysinEquivariance
    {X Z : Over (Spec (CommRingCat.of ℂ))} (ι : Z ⟶ X)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Z.left] [Smooth Z.hom] [IsProjective Z.hom]
    [IsClosedImmersion ι.left]
    (d r : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (hrel : r ≤ d)
    [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension (d - r) Z.hom]
    (k : ℕ) :
    let TX : TopCat := TopCat.of (ComplexPoint X)
    let TZ : TopCat := TopCat.of (ComplexPoint Z)
    let HtotX : Type := ⨁ j : ℕ, (Cohomology ℚ TX j : Type)
    let HtotZ : Type := ⨁ j : ℕ, (Cohomology ℚ TZ j : Type)
    letI : FiniteDimensional ℚ HtotX := (componentwiseBettiHodgeFacts X).1
    letI : FiniteDimensional ℚ HtotZ := (componentwiseBettiHodgeFacts Z).1
    let DX : RationalHodgeStructure HtotX := smoothProjectiveBettiHodgeStructure X
    let DZ : RationalHodgeStructure HtotZ := smoothProjectiveBettiHodgeStructure Z
    let nY : ℕ := 2 * d
    let nZ : ℕ := 2 * (d - r)
    let chartX := Classical.choose (complexChartTauOrientation d (ComplexPoint X))
    let oX := Classical.choose (Classical.choose_spec (complexChartTauOrientation d (ComplexPoint X)))
    let chartZ := Classical.choose (complexChartTauOrientation (d - r) (ComplexPoint Z))
    let oZ := Classical.choose (Classical.choose_spec (complexChartTauOrientation (d - r) (ComplexPoint Z)))
    letI : ChartedSpace (Fin nY → ℝ) (ComplexPoint X) := chartX
    letI : ChartedSpace (Fin nZ → ℝ) (ComplexPoint Z) := chartZ
    let ιTop : TZ ⟶ TX := TopCat.ofHom (Point.continuousMap ι)
    let pullback : HtotX →ₗ[ℚ] HtotZ :=
      DirectSum.lmap (fun j : ℕ => cohomologyMap ℚ j ιTop)
    let hshift : k + nY = (k + 2 * r) + nZ := by
      dsimp [nY, nZ]
      omega
    let gysin : Cohomology ℚ TZ k →ₗ[ℚ] Cohomology ℚ TX (k + 2 * r) :=
      complexOrientedGysinPushforwardNat ℚ nZ nY (ComplexPoint Z) (ComplexPoint X)
        oZ oX ιTop k (k + 2 * r) hshift
    (∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] HtotX),
      ξ ∈ DX.piece (a, b) →
        pullback.baseChange ℂ ξ ∈ DZ.piece (a, b)) ∧
    (∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ TZ k)),
      (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k).baseChange ℂ ξ ∈
          DZ.piece (a, b) →
        (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TX j : Type)) (k + 2 * r)).baseChange ℂ
          (gysin.baseChange ℂ ξ) ∈
          DX.piece (a + r, b + r)) ∧
    (∀ (a b : ℤ) (ξ : ℂ ⊗[ℚ] (Cohomology ℚ TZ k)),
      (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TZ j : Type)) k).baseChange ℂ ξ ∈
          (tateTwist DZ (-(r : ℤ))).piece (a, b) →
        (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ TX j : Type)) (k + 2 * r)).baseChange ℂ
          (gysin.baseChange ℂ ξ) ∈
          DX.piece (a, b)) := by
  dsimp only
  have hGysinShift := inclusionGysin_hodgeShift ι d r hrel k
  refine ⟨?_, hGysinShift, ?_⟩
  · intro a b ξ hξ
    rw [smoothProjectiveBettiHodgeStructure_piece] at hξ ⊢
    exact basePullbackTotalPreserves X Z ι (a, b) ⟨ξ, hξ, rfl⟩
  · intro a b ξ hξ
    have : FiniteDimensional ℚ
        (⨁ j : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Z)) j : Type)) :=
      (componentwiseBettiHodgeFacts Z).1
    have htwist : (tateTwist (smoothProjectiveBettiHodgeStructure Z) (-(r : ℤ))).piece (a, b) =
        (smoothProjectiveBettiHodgeStructure Z).piece (a - r, b - r) := by
      dsimp only [tateTwist]
      congr 1
    have h1 : (DirectSum.lof ℚ ℕ (fun j => (Cohomology ℚ (TopCat.of (ComplexPoint Z)) j : Type)) k).baseChange ℂ ξ ∈
        (smoothProjectiveBettiHodgeStructure Z).piece (a - r, b - r) := by
      rwa [← htwist]
    have h2 := hGysinShift (a - r) (b - r) ξ h1
    simpa [sub_add_cancel] using h2

end HodgeAtoms
