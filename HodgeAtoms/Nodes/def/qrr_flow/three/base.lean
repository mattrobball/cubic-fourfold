module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.api

import HodgeAtoms.Nodes.«def».qrr_flow.unstable.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.empty.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.degree_two_letters
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

/-- The constant term of the primary three-point cycle integrates the triple product. -/
theorem qrrFlowThreePair_base (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (a : Fin 3 → CohomologyRing F) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over 3).left :=
      (schemePower_projective_integral F 3).1
    letI : IsLocallyNoetherian (schemePower F.over 3).left :=
      (schemePower_projective_integral F 3).2.1
    letI : IsProjective (schemePower F.over 3).hom :=
      (schemePower_projective_integral F 3).2.2.1
    letI : LocallyOfFiniteType ((schemePower F.over 3).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F 3).2.2.2.1
    (((LinearMap.applyₗ' ℂ) (projectiveCycleClassTotal (schemePower F.over 3)
      (gwVirtualDimension F 3 0 - ∑ i : Fin 3, ((0 : Fin 3 → ℕ) i : ℤ) - (0 : ℤ))
      (qrrFlowTwistedEvaluationCyclePart F W hW V 3 0 0 0 0))).comp
      (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over 3)))))
      (externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) a) =
      tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over (a 0 * a 1 * a 2) 1 := by
  classical
  let D := TopologicalSpace.dim F.over.left
  let : SmoothOfRelativeDimension D F.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) F.over.hom)
  have hp : numericalPrimaryCorrelator F 3 0 a =
      tauCetiPoincarePairing D F.over (a 0 * a 1 * a 2) 1 := by
    have he : ![a 0, a 1, a 2] = a := by funext i; fin_cases i <;> rfl
    have h := (degree_zero_primary_correlators F D).1 (a 0) (a 1) (a 2)
    rw [he] at h
    rw [tauCetiPoincarePairing_apply, mul_one]
    exact h
  have h := qrrFlowTwistedCorrelator_snd_evalZero F W hW V 3 (fun _ => 0) 0 a
  rw [qrrTwistedCorrelator_empty_eq_C_complexDescendantCorrelator,
    complexDescendantCorrelator_zero_eq_numericalPrimaryCorrelator, hp,
    qrrFlowTwistedCorrelator_snd_apply_eq_sum, fiber_zero, Finset.sum_singleton,
    qrrFlowTwistedCorrelator_fst_expand] at h
  simp only [Polynomial.eval_finsetSum, flowMono_eval_zero] at h
  have he := congrArg (fun p : Polynomial ℂ => p.coeff 0) h
  rw [Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))] at he
  · rw [Finset.sum_eq_single 0] at he
    · simp only [ite_true, Polynomial.coeff_monomial, Finsupp.single_eq_same] at he
      exact he
    · intro r _ hr
      simp [hr]
    · intro hr
      rw [qrrFlowThreeCycle_zero F hW V _ 0 0 (.inr (Polynomial.notMem_support_iff.mp hr))]
      simp
  · intro j _ hj
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun r _ => ?_
    split <;> simp [Polynomial.coeff_monomial, hj]

end HodgeAtoms
