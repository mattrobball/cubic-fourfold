module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.RingTheory.PowerSeries.Derivative
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.chern_eval
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.product_cap
import HodgeAtoms.Nodes.«def».scheme_grr.todd_newton.newton_cap
import HodgeAtoms.Nodes.«def».singular_chern_character.newton_weighted_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_todd_operation_series_whitney

public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- The multiplicative class of a bundle `E` of rank `r` attached to a power series `Q` with
constant term one, in degree `k`, satisfies the recursion given by the logarithmic derivative of
`Q` and the Chern character of `E`. -/
@[blueprint "scheme_grr.todd_newton"]
theorem toddNewton (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (E : X.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r]
    (Q : PowerSeries ℚ) (hQ : PowerSeries.constantCoeff Q = 1) (γ : ℕ → ℚ)
    (hγ : Q * PowerSeries.mk γ = PowerSeries.X * PowerSeries.derivative Q) (k : ℕ) :
    (k : ℚ) • totalCap C sX k (chernEval C sX E (Q.multiplicativeSequence r k)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (γ p.1 * p.1.factorial) •
        (rationalChowCap C (gysinSystemOfInvertible C) sX p.1
            (chernCharacterOfFiniteLocallyFree C sX E p.1) *
          totalCap C sX p.2 (chernEval C sX E (Q.multiplicativeSequence r p.2))) := by
  classical
  have hpoly : (k : MvPolynomial (Fin r) ℚ) * Q.multiplicativeSequence r k =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        Q.multiplicativeSequence r p.1 *
          (MvPolynomial.C (γ p.2) * TauCeti.newtonMvPolynomial ℚ r p.2) := by
    have h := PowerSeries.natCast_mul_multiplicativeSequence (Q := Q) (n := r)
      (G := PowerSeries.mk γ) hγ k
    simp only [PowerSeries.coeff_mk] at h
    exact h
  calc (k : ℚ) • totalCap C sX k (chernEval C sX E (Q.multiplicativeSequence r k))
      = totalCap C sX k
          (chernEval C sX E ((k : MvPolynomial (Fin r) ℚ) * Q.multiplicativeSequence r k)) := by
        rw [chernEval_natCast_mul, totalCap_smul]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        totalCap C sX k (chernEval C sX E (Q.multiplicativeSequence r p.1 *
          (MvPolynomial.C (γ p.2) * TauCeti.newtonMvPolynomial ℚ r p.2))) := by
        rw [hpoly, chernEval_sum, totalCap_sum_finset]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (γ p.2 * (p.2.factorial : ℚ)) •
        (rationalChowCap C (gysinSystemOfInvertible C) sX p.2
            (chernCharacterOfFiniteLocallyFree C sX E p.2) *
          totalCap C sX p.1 (chernEval C sX E (Q.multiplicativeSequence r p.1))) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨a, b⟩ := p
        have hab : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [mul_comm (Q.multiplicativeSequence r a)
          (MvPolynomial.C (γ b) * TauCeti.newtonMvPolynomial ℚ r b),
          totalCap_chernEval_mul]
        refine (Finset.sum_eq_single_of_mem (b, a) ?_ ?_).trans ?_
        · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
        · intro q hq hne
          have hqsum : q.1 + q.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          by_cases h1 : q.1 = b
          · have h2 : q.2 ≠ a := by
              intro h2'
              exact hne (Prod.ext h1 h2')
            have hz2 : totalCap C sX q.2 (chernEval C sX E (Q.multiplicativeSequence r a)) = 0 :=
              totalCap_chernEval_eq_zero_of_isWeightedHomogeneous C sX E
                (HodgeAtoms.Stack.isWeightedHomogeneous_multiplicativeSequence Q r a) h2
            rw [hz2, mul_zero]
          · have hz1 : totalCap C sX q.1
                (chernEval C sX E (TauCeti.newtonMvPolynomial ℚ r b)) = 0 :=
              totalCap_chernEval_eq_zero_of_isWeightedHomogeneous C sX E
                (HodgeAtoms.newtonMvPolynomial_isWeightedHomogeneous ℚ r b) h1
            rw [chernEval_C_mul, totalCap_smul, hz1, smul_zero, zero_mul]
        · rw [chernEval_C_mul, totalCap_smul,
            totalCap_chernEval_newtonMvPolynomial C sX E r b, smul_smul, smul_mul_assoc]
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (γ p.1 * (p.1.factorial : ℚ)) •
        (rationalChowCap C (gysinSystemOfInvertible C) sX p.1
            (chernCharacterOfFiniteLocallyFree C sX E p.1) *
          totalCap C sX p.2 (chernEval C sX E (Q.multiplicativeSequence r p.2))) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
          omega
        · intro a₁ _ a₂ _ h
          have h' := Prod.ext_iff.mp h
          exact Prod.ext h'.2 h'.1
        · intro q hq
          refine ⟨(q.2, q.1), ?_, rfl⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
          omega
        · intro p _
          rfl

end HodgeAtoms.SchemeGRR
