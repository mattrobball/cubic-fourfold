module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.ev_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_closure

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Finite positive-pole expansions are stable under multiplication by zⁿ p(λ). -/
theorem base_pole_polynomial_shift (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
    let P (a : ℤ → BorelCohomologyRing F ℂ) :=
      ∃ v, FixedDivisorBorelPartialFractions F D v ∧ BorelLoopExpansionAtInfinity F ℂ v a
    ∀ (a : ℤ → BorelCohomologyRing F ℂ) (p : Polynomial ℂ) (n : ℕ),
      P a → P (fun i => Polynomial.aeval (borelLambda F ℂ) p * a (i - n)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro D P a p n ha
  obtain ⟨v, hv, he⟩ := ha
  let root (j : ℕ+) : LaurentPolynomial (OrdinaryCohomologyRing F ℂ) :=
    ((j : ℕ) : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) * LaurentPolynomial.T 1
  have comm (j : ℕ+) (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :
      Commute b (root j) :=
    (Nat.cast_commute (j : ℕ) b).symm.mul_right (LaurentPolynomial.commute_T 1 b).symm
  have den (j : ℕ+) : D j = localizedLambda F - fixedDivisorBorelLaurentEvaluation F (root j) := by
    have ht : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) = localizedZ F := by
      simpa using fixedDivisorBorelLaurentEvaluation_T_nat F 1
    unfold D root
    rw [map_mul, map_natCast, ht, Algebra.smul_def (R := ℂ) (A := LocalizedBorelLoopCohomology F ℂ) ((j : ℕ) : ℂ) (localizedZ F), map_natCast]
  have units (j : ℕ+) : IsUnit (D j) := by
    have hu := isUnit_neg_localizedLambda_add_smul_localizedZ F 0 (j : ℕ)
    rw [zero_add, Int.cast_natCast, neg_one_smul (R := ℂ) (localizedLambda F)] at hu
    simpa only [neg_add, neg_neg, sub_eq_add_neg, D] using hu.neg
  have hshift := fixedDivisorBorelPartialFractions_ev_mul F D (LaurentPolynomial.T (n : ℤ)) v hv
  rw [fixedDivisorBorelLaurentEvaluation_T_nat F] at hshift
  have hexp := borelLoopExpansionAtInfinity_z_pow_mul F ℂ n he
  rw [← localizedZ_def F] at hexp
  exact ⟨_, fixedDivisorBorelPartialFractions_polynomial_mul F D root comm den units p _ hshift,
    borelLoopExpansionAtInfinity_aeval_localizedLambda F p hexp⟩

end HodgeAtoms
