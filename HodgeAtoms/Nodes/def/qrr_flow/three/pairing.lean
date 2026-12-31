module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.api

import HodgeAtoms.Nodes.«def».qrr_flow.three.base
import HodgeAtoms.Nodes.«def».qrr_flow.three.recurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

/-- The fixed-class primary cycle paired against three insertions, one coefficient at a time. -/
theorem qrrFlowThreePointPairing (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (a : Fin 3 → CohomologyRing F) (j r : ℕ) (hj : j ≤ TopologicalSpace.dim F.over.left) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over 3).left :=
      (schemePower_projective_integral F 3).1
    letI : IsLocallyNoetherian (schemePower F.over 3).left :=
      (schemePower_projective_integral F 3).2.1
    letI : IsProjective (schemePower F.over 3).hom :=
      (schemePower_projective_integral F 3).2.2.1
    letI : LocallyOfFiniteType ((schemePower F.over 3).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F 3).2.2.2.1
    (((LinearMap.applyₗ' ℂ) (projectiveCycleClassTotal (schemePower F.over 3)
      (gwVirtualDimension F 3 0 - ∑ i : Fin 3, ((0 : Fin 3 → ℕ) i : ℤ) - (j : ℤ))
      (qrrFlowTwistedEvaluationCyclePart F W hW V 3 0 0 j r))).comp
      (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over 3)))))
      (externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) a) =
        (r.factorial : ℂ)⁻¹ * tauCetiPoincarePairing (TopologicalSpace.dim F.over.left)
          F.over (a 0 * a 1 * a 2) (((twistExponent F V) ^ r).coeff j) := by
  classical
  induction r generalizing j a with
  | zero =>
    by_cases hj0 : j = 0
    · subst j
      simpa using qrrFlowThreePair_base F hW V a
    · rw [qrrFlowTwistedEvaluationCyclePart_pos_zero F W hW V 3 0 0 j hj0]
      simp [Polynomial.coeff_one, hj0]
  | succ r ih =>
    have hn : (r : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    apply mul_left_cancel₀ hn
    rw [qrrFlowThreePair_recurrence F hW V a j r hj, pow_succ', Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l => (twistExponent F V).coeff k * ((twistExponent F V) ^ r).coeff l)]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev,
      ← mul_assoc, mul_comm ((r : ℂ) + 1) _, mul_assoc _ _ ((r : ℂ) + 1),
      inv_mul_cancel₀ hn, mul_one, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [twistExponent_coeff_le F V hW k (hk'.trans hj), Finset.sum_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only
    rw [ih _ (j - k) ((Nat.sub_le _ _).trans hj), smul_mul_assoc, map_smul, smul_eq_mul]
    have h2 : ![a 0, a 1, a 2 * bundleChernCharacter F (V α) k] 2 =
        a 2 * bundleChernCharacter F (V α) k := rfl
    simp only [h2, Matrix.cons_val_zero, Matrix.cons_val_one,
      tauCetiPoincarePairing_apply, mul_assoc]
    ring

end HodgeAtoms
