module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicTopology.Singular.Cap.Naturality
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology AlgebraicTopology.Singular
open CategoryTheory MonoidalCategory
open scoped DirectSum

namespace HodgeAtoms

/-- Integrating a complex top-degree class on a smooth projective complex variety is evaluating
it on the rational fundamental class. -/
theorem integration_lof_complexBettiCompare (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left]
    (x : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (2 * N)) :
    integration N Y
        (DirectSum.lof ℂ ℕ (fun n => Cohomology ℂ (TopCat.of (ComplexPoint Y)) n) (2 * N)
          (complexBettiCompare (TopCat.of (ComplexPoint Y)) (2 * N) x)) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) (2 * N) x
        (rationalFundamentalClass N Y) := by
  rw [integration_eq_mixedKroneckerPairing]
  have hcomp : (DirectSum.lof ℂ ℕ (fun n => Cohomology ℂ (TopCat.of (ComplexPoint Y)) n) (2 * N)
      (complexBettiCompare (TopCat.of (ComplexPoint Y)) (2 * N) x)) (2 * N) =
      complexBettiCompare (TopCat.of (ComplexPoint Y)) (2 * N) x :=
    DirectSum.lof_apply _ _ _
  rw [hcomp]
  have hcancel : (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y)) (2 * N)).hom
      (complexBettiCompare (TopCat.of (ComplexPoint Y)) (2 * N) x) = x :=
    ConcreteCategory.congr_hom
      (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y)) (2 * N)).inv_hom_id x
  rw [hcancel]

/-- The complex Poincaré pairing of two homogeneous classes of complementary degrees is the
evaluation of their cup product on the rational fundamental class. -/
theorem tauCetiPoincarePairing_lof_lof (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left]
    (p q : ℕ) (h : p + q = 2 * N)
    (a : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) p)
    (b : (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) q) :
    tauCetiPoincarePairing N Y
        (DirectSum.lof ℂ ℕ (fun n => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) p a)
        (DirectSum.lof ℂ ℕ (fun n => (TopCat.of (ComplexPoint Y)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n) q b) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) (2 * N)
        ((TopCat.of (ComplexPoint Y)).singularCup ℂ (λ_ _).inv (λ_ _).hom p q (2 * N) h a b)
        (rationalFundamentalClass N Y) := by
  let T : TopCat := TopCat.of (ComplexPoint Y)
  let H : ℕ → Type := fun n => T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
  have hmul : DirectSum.lof ℂ ℕ H p a * DirectSum.lof ℂ ℕ H q b =
      DirectSum.lof ℂ ℕ H (2 * N) (T.singularCup ℂ (λ_ _).inv (λ_ _).hom p q (2 * N) h a b) := by
    have hgen : ∀ (n : ℕ) (hn : p + q = n), DirectSum.lof ℂ ℕ H p a * DirectSum.lof ℂ ℕ H q b =
        DirectSum.lof ℂ ℕ H n (T.singularCup ℂ (λ_ _).inv (λ_ _).hom p q n hn a b) := by
      rintro _ rfl
      rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of]
      rfl
    exact hgen _ h
  rw [tauCetiPoincarePairing_apply]
  refine Eq.trans ?_ (integration_lof_complexBettiCompare N Y _)
  refine congrArg (integration N Y) ?_
  refine (congrArg _ hmul).trans ?_
  exact DirectSum.lmap_lof _ _ _

/-- Evaluating a rational cup product on a homology class is evaluating the second factor on
the cap product of the first factor with that class. -/
theorem singularKronecker_singularCup_eq_cap (T : TopCat.{0}) (p q : ℕ)
    (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
    (b : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)
    (z : Homology ℚ T (p + q)) :
    (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (p + q)
        (T.singularCup ℚ (λ_ _).inv (λ_ _).hom p q (p + q) rfl a b)).hom z =
      (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ q b).hom
        (standardCapCohomologyLinear ℚ T p q
          ((cochainModelComparison ℚ T p).symm.toLinearEquiv.toLinearMap a) z) := by
  rw [(canonical_cohomology_cap_evaluation_comparison ℚ T).2.2.2.2 p q _ _ z,
    singularCapCohomologyModelComparison_bettiHcCochainIso ℚ T p q _ z]
  have ha : ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) p).mapIso
      (bettiHcCochainIso ℚ T)).hom.hom a =
        (cochainModelComparison ℚ T p).symm.toLinearEquiv.toLinearMap a := by
    rw [cochainModelComparison_eq_homologyMapIso ℚ T p]
    rfl
  rw [ha]

/-- Evaluating the cup product of two complexified rational classes on a rational homology class
of the total degree is the complex image of evaluating the second class on the cap product of
the first class with that homology class. -/
theorem mixedKronecker_rationalToComplex_cup_eq_cap (T : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
    (b : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)
    (z : Homology ℚ T n) :
    mixedKroneckerPairing ℂ T n
        (T.singularCup ℂ (λ_ _).inv (λ_ _).hom p q n h
          (rationalToComplexCohomology T p a) (rationalToComplexCohomology T q b)) z =
      algebraMap ℚ ℂ
        ((T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ q b).hom
          (standardCapCohomologyLinear ℚ T p q
            ((cochainModelComparison ℚ T p).symm.toLinearEquiv.toLinearMap a)
            (cast (congrArg (fun i => (Homology ℚ T i : Type)) h.symm) z))) := by
  subst h
  rw [mixedKronecker_rationalToComplex_cup, mixedKroneckerPairing_rat_apply,
    singularKronecker_singularCup_eq_cap]
  rfl

/-- The rational cap product on the complex points of a smooth projective variety is the
standard cap product with the rational fundamental class. -/
theorem complexPointRationalCap_eq_standardCap
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (k : ℕ) (hk : k ≤ m)
    (h : 2 * m - 2 * k + 2 * k = 2 * m)
    (a : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (2 * m - 2 * k)).obj (Opposite.op (TopCat.of (ComplexPoint X)))) :
    complexPointRationalCap X m k hk a =
      standardCapCohomologyLinear ℚ (TopCat.of (ComplexPoint X)) (2 * m - 2 * k) (2 * k)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X))
          (2 * m - 2 * k)).symm.toLinearEquiv.toLinearMap a)
        (cast (congrArg (fun i => (Homology ℚ (TopCat.of (ComplexPoint X)) i : Type)) h.symm)
          (rationalFundamentalClass m X)) := by
  rw [complexPointRationalCap_eq]
  let ori := complexChartTauOrientation m (ComplexPoint X)
  let _ : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint X) := ori.choose
  have hX := rationalFundamentalClass_eq_coeff m X
  refine (capFundamentalClass_standard ℚ (2 * m) (ComplexPoint X) ori.choose_spec.choose
    (2 * m - 2 * k) (2 * k) h _).trans ?_
  exact congrArg (fun z => standardCapCohomologyLinear ℚ (TopCat.of (ComplexPoint X))
    (2 * m - 2 * k) (2 * k) ((cochainModelComparison ℚ (TopCat.of (ComplexPoint X))
      (2 * m - 2 * k)).symm.toLinearEquiv.toLinearMap a)
    (cast (congrArg (fun i => (Homology ℚ (TopCat.of (ComplexPoint X)) i : Type)) h.symm) z))
    hX.symm

end HodgeAtoms
