module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.rational_comparison
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.BigOperators

open AlgebraicGeometry CategoryTheory MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

public section

namespace HodgeAtoms

/-- Extending coefficients from rational to complex singular cohomology preserves
products in the total cohomology ring. -/
theorem rationalToComplexMap_mul (Z : Type) [TopologicalSpace Z]
    (a b : OrdinaryCohomologyRing Z ℚ) :
    DirectSum.map (rationalToComplexCohomology (TopCat.of Z)) (a * b) =
      DirectSum.map (rationalToComplexCohomology (TopCat.of Z)) a *
        DirectSum.map (rationalToComplexCohomology (TopCat.of Z)) b := by
  classical
  have hmulℚ : ∀ (p q : ℕ)
      (α : ↥((TopCat.of Z).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p))
      (β : ↥((TopCat.of Z).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)),
      (DirectSum.of _ p α * DirectSum.of _ q β : OrdinaryCohomologyRing Z ℚ) =
        DirectSum.of _ (p + q)
          ((TopCat.of Z).singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl α β) :=
    fun p q α β => (singularCohomologyCupAlgebra (TopCat.of Z) ℚ).1 p q α β
  induction a using DirectSum.induction_on with
  | zero => simp
  | of p α =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | of q β =>
      rw [hmulℚ, DirectSum.map_of, DirectSum.map_of, DirectSum.map_of]
      simp only [← rationalToComplexLinear_apply]
      rw [ordinaryCohomologyRing_of_mul_of Z rfl]
      congr 1
      exact rationalToComplexLinear_cup (TopCat.of Z) p q α β
    | add y₁ y₂ hy₁ hy₂ => simp [map_add, mul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, add_mul, hx₁, hx₂]

/-- On rational insertions, the fixed-class descendant correlator at exponent zero,
viewed in complex numbers, is the primary correlator of the complexified insertions. -/
theorem descendantCorrelators_one_cast_eq_primaryCorrelator
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (α : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    ((descendantCorrelators Y n (fun _ => 0)).1 β α : ℚ) =
      primaryCorrelator Y n β
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α) := by
  classical
  by_cases hneg : Stack.gwVirtualDimension Y n β < 0
  · calc ((descendantCorrelators Y n (fun _ => 0)).1 β α : ℚ) = ((0 : ℚ) : ℂ) := by
          rw [(descendantCorrelators_zero_apply_cases Y n β α).1 hneg]
      _ = 0 := Rat.cast_zero
      _ = primaryCorrelator Y n β
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α) :=
          (Stack.primaryCorrelator_eq_zero_of_neg Y n β hneg _).symm
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le
      (show (0 : ℤ) ≤ Stack.gwVirtualDimension Y n β by omega)
    -- Coefficient change preserves products and the external cup product.
    have change_one :
        DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n))))
          (1 : OrdinaryCohomologyRing (ComplexPoint (schemePower Y.over n)) ℚ) = 1 := by
      have h1ℚ : (1 : OrdinaryCohomologyRing (ComplexPoint (schemePower Y.over n)) ℚ) =
          DirectSum.of _ 0 ((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCochainComplex
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) |>.homologyπ 0
            ((TopCat.of (ComplexPoint (schemePower Y.over n))).constSingularCocycle ℚ
              (𝟙 (ModuleCat.of ℚ ℚ)))) :=
        (singularCohomologyCupAlgebra
          (TopCat.of (ComplexPoint (schemePower Y.over n))) ℚ).2.1
      have h1ℂ : (1 : OrdinaryCohomologyRing (ComplexPoint (schemePower Y.over n)) ℂ) =
          DirectSum.of _ 0 ((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCochainComplex
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) |>.homologyπ 0
            ((TopCat.of (ComplexPoint (schemePower Y.over n))).constSingularCocycle ℂ
              (𝟙 (ModuleCat.of ℂ ℂ)))) :=
        (singularCohomologyCupAlgebra
          (TopCat.of (ComplexPoint (schemePower Y.over n))) ℂ).2.1
      rw [h1ℚ, h1ℂ, DirectSum.map_of]
      congr 1
      rw [← rationalToComplexLinear_apply, rationalToComplexLinear_one]
    have hlistprod : ∀ (l : List (OrdinaryCohomologyRing (ComplexPoint (schemePower Y.over n)) ℚ)),
        DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n)))) (l.prod) =
          (l.map (DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n)))))).prod := by
      intro l
      induction l with
      | nil => simp [change_one]
      | cons a t ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons, rationalToComplexMap_mul, ih]
    have hpull : ∀ (α' : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) (i : Fin n),
        ordinaryCohomologyPullback ℂ
          (Stack.schemePowerProjTop Y.over n i).hom
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (α' i)) =
        DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n))))
          (ordinaryCohomologyPullback ℚ (Stack.schemePowerProjTop Y.over n i).hom (α' i)) := by
      intro α' i
      ext r
      show ((ordinaryCohomologyPullback ℂ (Stack.schemePowerProjTop Y.over n i).hom).toLinearMap
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (α' i))) r =
        (DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n))))
          ((ordinaryCohomologyPullback ℚ (Stack.schemePowerProjTop Y.over n i).hom).toLinearMap
            (α' i))) r
      rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap]
      simp only [DirectSum.lmap_apply, DirectSum.map_apply]
      exact rationalToComplexCohomology_naturality (Stack.schemePowerProjTop Y.over n i) r
        ((α' i) r)
    have hcup : ∀ α' : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
        externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
            (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α') =
          DirectSum.map (rationalToComplexCohomology
              (TopCat.of (ComplexPoint (schemePower Y.over n))))
            (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α') := by
      intro α'
      rw [externalCupProduct_eq_def, externalCupProduct_eq_def]
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
      rw [hlistprod]
      congr 1
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
      apply List.map_congr_left
      intro i _
      exact hpull α' i
    have hcup_comp : ((externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α))
        (2 * d)) =
        rationalToComplexCohomology
          (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
          ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α) (2 * d)) := by
      have hcomp := congrArg (fun x : OrdinaryCohomologyRing
          (ComplexPoint (schemePower Y.over n)) ℂ => x (2 * d)) (hcup α)
      simpa only [DirectSum.map_apply] using hcomp
    rw [(descendantCorrelators_zero_apply_cases Y n β α).2 d hd,
      Stack.primaryCorrelator_eq_pairing Y n β d hd]
    calc ((mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
          (DirectSum.component ℚ ℕ
            (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * d)
            (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α))
          (Stack.evaluationCycleClass Y n β d
            (Stack.virtualFundamentalClass Y n β (d : ℤ))) : ℚ) : ℂ)
        = (((mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
            ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α) (2 * d)))
          (Stack.evaluationCycleClass Y n β d
            (Stack.virtualFundamentalClass Y n β (d : ℤ))) : ℚ) : ℂ) := rfl
      _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
          (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
            ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α) (2 * d)))
          (Stack.evaluationCycleClass Y n β d
            (Stack.virtualFundamentalClass Y n β (d : ℤ))) :=
          (liebermanRationalStructurePairingCompatibility _ _ _ _).symm
      _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
          ((externalCupProduct ℂ n (Stack.schemePowerProjTop Y.over n)
            (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ α))
            (2 * d))
          (Stack.evaluationCycleClass Y n β d
            (Stack.virtualFundamentalClass Y n β (d : ℤ))) := by
          rw [hcup_comp]

/-- Permuting homogeneous rational insertions of the numerical-degree descendant
correlator at exponent zero multiplies its value by the Koszul sign of the
permutation. -/
theorem descendantCorrelators_two_perm_homogeneous
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (σ : Equiv.Perm (Fin n))
    (r : Fin n → ℕ)
    (a : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (r i))) :
    (descendantCorrelators Y n (fun _ => 0)).2 d
        (fun i => DirectSum.of _ (r (σ i)) (a (σ i))) =
      ((bulkKoszulSign (fun i => (r i : ℤ)) σ : ℚ)) •
        (descendantCorrelators Y n (fun _ => 0)).2 d
          (fun i => DirectSum.of _ (r i) (a i)) := by
  classical
  apply Rat.cast_injective (α := ℂ)
  rw [descendantCorrelators_snd_apply, descendantCorrelators_snd_apply, smul_eq_mul]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [descendantCorrelators_one_cast_eq_primaryCorrelator,
    descendantCorrelators_one_cast_eq_primaryCorrelator]
  have htuple : (DirectSum.map (rationalToComplexCohomology
        (TopCat.of (ComplexPoint Y.over))) ∘
        (fun i => DirectSum.of _ (r (σ i)) (a (σ i)))) =
      (fun i => DirectSum.of _ (r (σ i))
        (rationalToComplexCohomology _ (r (σ i)) (a (σ i)))) := by
    funext i
    simp [DirectSum.map_of]
  have htuple2 : (DirectSum.map (rationalToComplexCohomology
        (TopCat.of (ComplexPoint Y.over))) ∘
        (fun i => DirectSum.of _ (r i) (a i))) =
      (fun i => DirectSum.of _ (r i)
        (rationalToComplexCohomology _ (r i) (a i))) := by
    funext i
    simp [DirectSum.map_of]
  rw [htuple, htuple2]
  exact primaryCorrelator_perm_homogeneous Y n β σ r
    (fun i => rationalToComplexCohomology _ (r i) (a i))

end HodgeAtoms
