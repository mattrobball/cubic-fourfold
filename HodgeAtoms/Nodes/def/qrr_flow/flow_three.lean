module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

import HodgeAtoms.Nodes.«def».qrr_flow.three.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.pairing
import HodgeAtoms.Nodes.«def».qrr_flow.unstable.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

/-- The degree-zero three-point numerical flow correlator is zero for nonzero descendant powers. At zero powers it pairs the product of insertions with the truncated exponential of u times the normalized twist exponent. -/
theorem qrrFlowTwistedCorrelator_snd_three (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) :
    let D : ℕ := TopologicalSpace.dim F.over.left
    -- the constants `c λ⁻ᵏ`
    let s : ℂ → ℕ → Polynomial (Polynomial ℂ) := fun c κ =>
      Polynomial.C (Polynomial.monomial κ c)
    let C := fun n (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin n → ℕ) =>
      (qrrFlowTwistedCorrelator F W hW V n k).2 d
    ∀ k a, C 3 0 k a = if k = 0 then
        ∑ r ∈ Finset.range (D + 1), ∑ q ∈ Finset.range (D + 1),
          s ((r.factorial : ℂ)⁻¹ * tauCetiPoincarePairing D F.over (a 0 * a 1 * a 2)
            (((twistExponent F V) ^ r).coeff q)) q * Polynomial.X ^ r else 0 := by
  classical
  intro D s C k a
  dsimp only [C]
  rw [qrrFlowTwistedCorrelator_snd_apply_eq_sum, fiber_zero, Finset.sum_singleton]
  split
  · rename_i hk
    subst k
    rw [qrrFlowTwistedCorrelator_fst_expand, Finset.sum_comm (s := Finset.range (D + 1))
      (t := Finset.range (D + 1))]
    have hd : (Stack.gwVirtualDimension F 3 0 - ∑ i : Fin 3, ((0 : Fin 3 → ℕ) i : ℤ)).toNat = D := by
      let : SmoothOfRelativeDimension D F.structureMap :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left) F.over.hom)
      simp [Stack.gwVirtualDimension_eq F D]
    apply Finset.sum_congr (congrArg (fun m => Finset.range (m + 1)) hd)
    intro j hj
    have hj' : j ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    apply Finset.sum_congr_of_eq_on_inter
    · intro r _ hr
      have hz := pow_eq_zero_of_le (Nat.le_of_not_gt (Finset.mem_range.not.mp hr))
        (twistExponent_pow_eq_zero F V)
      rw [qrrFlowThreePointPairing F hW V a j r hj', hz]
      simp
    · intro r _ hr
      have hz := qrrFlowThreePointPairing F hW V a j r hj'
      rw [qrrFlowThreeCycle_zero F hW V 0 j r (.inr (Polynomial.notMem_support_iff.mp hr))] at hz
      rw [← hz]
      simp [s]
    · intro r _ _
      rw [qrrFlowThreePointPairing F hW V a j r hj']
      exact Polynomial.C_mul_X_pow_eq_monomial.symm
  · rename_i hk
    rw [qrrFlowTwistedCorrelator_fst_expand]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
    rw [qrrFlowThreeCycle_zero F hW V k j r (.inl hk)]
    simp only [map_zero, LinearMap.zero_comp, LinearMap.zero_apply]

end HodgeAtoms
