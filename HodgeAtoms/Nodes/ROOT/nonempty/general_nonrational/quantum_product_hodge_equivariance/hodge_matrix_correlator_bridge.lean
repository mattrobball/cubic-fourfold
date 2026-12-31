module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.cochain_total_comparison
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- The numerical genus-zero primary correlator on the complex classes of the basis elements is the
complexification of the rational descendant correlator of exponent zero on the transported basis. -/
@[blueprint "hodge_matrix_correlator_bridge"]
theorem hodgeMatrix_correlator_bridge
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let HQ : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let H := DirectSum ℕ HQ
    let compareQ : H ≃ₗ[ℚ] (⨁ n : ℕ, Singular.Cohomology ℚ T n) :=
      cochainTotalComparison T
    let basis := φ.map compareQ.symm
    letI : FiniteDimensional ℚ H := Module.Finite.of_basis basis
    let γ := bulkCorrelatorInsertion Y (fun t => φ t)
    ∀ (n : ℕ) (c : effectiveNumericalCurveClasses Y.structureMap) (u : Fin n → Fin (L + 1)),
      algebraMap ℚ ℂ ((descendantCorrelators Y n (fun _ => 0)).2 c (fun t => basis (u t))) =
        numericalPrimaryCorrelator Y n c (fun t => γ (u t)) := by
  intro T HQ H compareQ basis γ n c u
  have hγ : ∀ j, γ j = DirectSum.map (rationalToComplexCohomology T) (basis j) := by
    intro j
    ext r
    show (bulkCorrelatorInsertion Y (fun t => φ t) j) r =
      rationalToComplexCohomology T r ((basis j) r)
    have hbasis : (basis j) r = (cochainModelComparison ℚ T r).hom ((φ j) r) := by
      have h1 : compareQ (basis j) = φ j := by
        show compareQ (compareQ.symm (φ j)) = φ j
        exact LinearEquiv.apply_symm_apply _ _
      have hcomp : ∀ y : H, (compareQ y) r =
          (cochainModelComparison ℚ T r).symm.toLinearEquiv (y r) := by
        intro y
        show ((DirectSum.congrLinearEquiv
          (fun k => (cochainModelComparison ℚ T k).symm.toLinearEquiv)) y) r = _
        rw [DirectSum.coe_congrLinearEquiv]
        simp [DirectSum.lmap_apply]
      have h2 := congrArg (fun x : ⨁ k : ℕ, Singular.Cohomology ℚ T k => x r) h1
      rw [hcomp] at h2
      have h3 : (basis j) r =
          ((cochainModelComparison ℚ T r).symm.toLinearEquiv).symm ((φ j) r) := by
        rw [LinearEquiv.eq_symm_apply]
        exact h2
      have hconv : ((cochainModelComparison ℚ T r).symm.toLinearEquiv).symm ((φ j) r) =
          (cochainModelComparison ℚ T r).hom ((φ j) r) := by
        rfl
      rw [hconv] at h3
      exact h3
    rw [hbasis, rationalToComplexCohomology_apply, bulkCorrelatorInsertion_eq_def]
    simp only [DirectSum.map_apply, AddMonoidHom.comp_apply, ModuleCat.hom_comp,
      actualComplexPointSingularCohomologyULiftIso_eq_mapIso, Functor.mapIso_hom,
      Functor.mapIso_inv, HomologicalComplex.homologyFunctor_map,
      (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y.over))).2.2.1,
      ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply]
    rfl
  have hcup : ∀ (α : Fin n → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) r)) (m : ℕ),
      (externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
          (fun t => DirectSum.map (rationalToComplexCohomology T) (α t))) m =
        rationalToComplexCohomology (TopCat.of (ComplexPoint (schemePower Y.over n))) m
          ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α) m) := by
    have hΦmul : ∀ x y : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r),
        DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n)))) (x * y) =
          DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n)))) x *
          DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n)))) y := by
      intro x y
      induction x using DirectSum.induction_on with
      | zero => simp
      | of p a =>
        induction y using DirectSum.induction_on with
        | zero => simp
        | of q b =>
          have hcup := (rationalToComplex_pullback_cup_unit
            (𝟙 (TopCat.of (ComplexPoint (schemePower Y.over n))))).2.1 p q a b
          simp only [(singularCohomologyCupAlgebra
              (TopCat.of (ComplexPoint (schemePower Y.over n))) ℚ).1,
            (singularCohomologyCupAlgebra
              (TopCat.of (ComplexPoint (schemePower Y.over n))) ℂ).1, DirectSum.map_of]
          exact congrArg (DirectSum.of _ (p + q)) hcup
        | add y₁ y₂ ih₁ ih₂ => simp [mul_add, add_mul, map_add, ih₁, ih₂]
      | add x₁ x₂ ih₁ ih₂ => simp [add_mul, mul_add, map_add, ih₁, ih₂]
    have hΦone : DirectSum.map (rationalToComplexCohomology
          (TopCat.of (ComplexPoint (schemePower Y.over n))))
        (1 : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) =
        (1 : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) := by
      calc DirectSum.map (rationalToComplexCohomology
              (TopCat.of (ComplexPoint (schemePower Y.over n))))
            (1 : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
          = DirectSum.of _ 0 (rationalToComplexCohomology
              (TopCat.of (ComplexPoint (schemePower Y.over n))) 0
              (((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCochainComplex
                (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ 0
                ((TopCat.of (ComplexPoint (schemePower Y.over n))).constSingularCocycle ℚ
                  (𝟙 (ModuleCat.of ℚ ℚ))))) := by
            rw [(singularCohomologyCupAlgebra
              (TopCat.of (ComplexPoint (schemePower Y.over n))) ℚ).2.1, DirectSum.map_of]
        _ = DirectSum.of _ 0
              (((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCochainComplex
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
                ((TopCat.of (ComplexPoint (schemePower Y.over n))).constSingularCocycle ℂ
                  (𝟙 (ModuleCat.of ℂ ℂ)))) :=
            congrArg (DirectSum.of _ 0) (rationalToComplex_pullback_cup_unit
              (𝟙 (TopCat.of (ComplexPoint (schemePower Y.over n))))).2.2
        _ = 1 := ((singularCohomologyCupAlgebra
              (TopCat.of (ComplexPoint (schemePower Y.over n))) ℂ).2.1).symm
    have hpull : ∀ (i : Fin n)
        (x : ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)),
        DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n))))
          (ordinaryCohomologyPullback ℚ (Stack.schemePowerProjTop Y.over n i).hom x) =
        ordinaryCohomologyPullback ℂ (Stack.schemePowerProjTop Y.over n i).hom
          (DirectSum.map (rationalToComplexCohomology T) x) := by
      intro i x
      ext r
      have h1 : ((ordinaryCohomologyPullback ℚ (Stack.schemePowerProjTop Y.over n i).hom x) r) =
          TopCat.singularCohomologyMap (Stack.schemePowerProjTop Y.over n i) r (x r) :=
        Stack.ordinaryCohomologyPullback_apply ℚ _ x r
      have h3 : ((ordinaryCohomologyPullback ℂ (Stack.schemePowerProjTop Y.over n i).hom
            (DirectSum.map (rationalToComplexCohomology T) x)) r) =
          TopCat.singularCohomologyMap (Stack.schemePowerProjTop Y.over n i) r
            ((DirectSum.map (rationalToComplexCohomology T) x) r) :=
        Stack.ordinaryCohomologyPullback_apply ℂ _ _ r
      simp only [DirectSum.map_apply, h1, h3]
      have h := (rationalToComplex_pullback_cup_unit (Stack.schemePowerProjTop Y.over n i)).1 r
      have h2 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (x r)
      simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply] at h2
      exact h2
    intro α m
    have htot : DirectSum.map (rationalToComplexCohomology
          (TopCat.of (ComplexPoint (schemePower Y.over n))))
        (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α) =
        externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
          (fun t => DirectSum.map (rationalToComplexCohomology T) (α t)) := by
      rw [externalCupProduct_eq_def, externalCupProduct_eq_def]
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
      have hprod : ∀ l : List (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)),
          DirectSum.map (rationalToComplexCohomology
              (TopCat.of (ComplexPoint (schemePower Y.over n)))) l.prod =
            (l.map (DirectSum.map (rationalToComplexCohomology
              (TopCat.of (ComplexPoint (schemePower Y.over n)))))).prod := by
        intro l
        induction l with
        | nil => simp [hΦone]
        | cons a l ih => simp [List.prod_cons, hΦmul, ih]
      rw [hprod]
      congr 1
      simp only [List.map_ofFn]
      congr 1
      funext i
      exact hpull i (α i)
    calc (externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
            (fun t => DirectSum.map (rationalToComplexCohomology T) (α t))) m
        = (DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n))))
            (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α)) m := by
          rw [htot]
      _ = rationalToComplexCohomology (TopCat.of (ComplexPoint (schemePower Y.over n))) m
            ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α) m) := by
          rw [DirectSum.map_apply]
  have hmain : ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint Y.over))
      (α : Fin n → ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) r)),
      algebraMap ℚ ℂ ((descendantCorrelators Y n (fun _ => 0)).1 β α) =
        primaryCorrelator Y n β
          (fun t => DirectSum.map (rationalToComplexCohomology T) (α t)) := by
    intro β α
    by_cases hneg : Stack.gwVirtualDimension Y n β < 0
    · rw [(descendantCorrelators_zero_apply_cases Y n β α).1 hneg,
        Stack.primaryCorrelator_eq_zero_of_virtualDimension_neg Y n β hneg]
      simp
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, Stack.gwVirtualDimension Y n β = (d : ℤ) :=
        ⟨(Stack.gwVirtualDimension Y n β).toNat,
          (Int.toNat_of_nonneg (not_lt.mp hneg)).symm⟩
      rw [(descendantCorrelators_zero_apply_cases Y n β α).2 d hd,
        Stack.primaryCorrelator_eq_pairing Y n β d hd, hcup α (2 * d),
        liebermanRationalStructurePairingCompatibility, eq_ratCast]
      congr 1 <;> rfl
  have hdesc2 : (descendantCorrelators Y n (fun _ => 0)).2 c (fun t => basis (u t)) =
      ∑ β ∈ (representedStableMapHomologyClasses_finite Y c).toFinset,
        (descendantCorrelators Y n (fun _ => 0)).1 β (fun t => basis (u t)) :=
    descendantCorrelators_snd_apply Y n c (fun t => basis (u t))
  rw [hdesc2, map_sum,
    numericalPrimaryCorrelator_eq_sum Y n c
      ((representedStableMapHomologyClasses_finite Y c).toFinset)
      (fun β => Set.Finite.mem_toFinset _) (fun t => γ (u t))]
  apply Finset.sum_congr rfl
  intro β _
  rw [hmain β (fun t => basis (u t))]
  congr 1
  funext t
  exact (hγ (u t)).symm

end HodgeAtoms
