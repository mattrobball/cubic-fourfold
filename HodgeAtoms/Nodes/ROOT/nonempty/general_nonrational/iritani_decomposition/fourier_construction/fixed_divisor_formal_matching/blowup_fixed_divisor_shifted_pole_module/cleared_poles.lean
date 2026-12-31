module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.ev_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.commuting_poles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_closure

public section

open CategoryTheory

namespace HodgeAtoms

/-- Polynomial numerators commute with the central shifted factors and act on
the partial fractions by left multiplication. -/
theorem fixedDivisorBorelPartialFractions_numerator (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (den : ℕ+ → LocalizedBorelLoopCohomology F ℂ)
      (root : ℕ+ → LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (∀ k b, Commute b (root k)) →
      (∀ k, den k = localizedLambda F - fixedDivisorBorelLaurentEvaluation F (root k)) →
      (∀ k, IsUnit (den k)) →
      ∀ q : BorelLoopCohomologyRing F ℂ,
        (∀ k, Commute (den k) (borelLoopToRational F q)) ∧
        ∀ x, FixedDivisorBorelPartialFractions F den x →
          FixedDivisorBorelPartialFractions F den (borelLoopToRational F q * x) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro den root hr hd hu q
  let Q := fun r : LocalizedBorelLoopCohomology F ℂ =>
    (∀ k, Commute (den k) r) ∧ ∀ x, FixedDivisorBorelPartialFractions F den x →
      FixedDivisorBorelPartialFractions F den (r * x)
  have ha (r s) (h : Q r) (g : Q s) : Q (r + s) := by
    refine ⟨fun k => (h.1 k).add_right (g.1 k), fun x hx => ?_⟩
    rw [add_mul]
    exact fixedDivisorBorelPartialFractions_add F den _ _ (h.2 x hx) (g.2 x hx)
  have hm (r s) (h : Q r) (g : Q s) : Q (r * s) := by
    refine ⟨fun k => (h.1 k).mul_right (g.1 k), fun x hx => ?_⟩
    rw [mul_assoc]
    exact h.2 _ (g.2 x hx)
  have hl (x : LocalizedBorelLoopCohomology F ℂ) : Commute (localizedLambda F) x := by
    rw [localizedLambda_def]
    exact Algebra.commutes _ _
  have he (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :
      Q (fixedDivisorBorelLaurentEvaluation F b) := by
    refine ⟨?_, fixedDivisorBorelPartialFractions_ev_mul F den b⟩
    intro k
    rw [hd]
    exact (hl _).sub_left ((hr k b).symm.map (fixedDivisorBorelLaurentEvaluation F))
  have hp (n : ℕ) : Q (localizedLambda F ^ n) := by
    refine ⟨fun k => (hl (den k)).symm.pow_right n, ?_⟩
    intro x hx
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact fixedDivisorBorelPartialFractions_lambda_mul F den root hr hd hu _ ih
  have hb (c : BorelCohomologyRing F ℂ) : Q (borelLoopToRational F (Polynomial.C c)) := by
    obtain ⟨e, hc, hx⟩ := borelTrivialActionPolynomial F (fun _ _ => rfl)
    obtain ⟨p, rfl⟩ := e.surjective c
    induction p using Polynomial.induction_on' with
    | add p r h g =>
      rw [map_add, map_add, map_add]
      exact ha _ _ h g
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hc, hx, map_mul, map_pow,
        borelLoopToRational_mul, borelLoopToRational_pow, borelLoopToRational_C_lambda,
        borelLoopToRational_C_ordinary F (fun _ _ => rfl) a, ← embedOrdinaryToLocalized_spec.1 F a,
        ← (fixedDivisorBorelLaurentEvaluation_spec F).1 a]
      exact hm _ _ (he _) (hp n)
  change Q (borelLoopToRational F q)
  induction q using Polynomial.induction_on' with
  | add p r h g =>
    rw [map_add]
    exact ha _ _ h g
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, borelLoopToRational_mul,
      borelLoopToRational_pow, borelLoopToRational_X, ← fixedDivisorBorelLaurentEvaluation_T_nat F n]
    exact hm _ _ (hb a) (he _)

/-- A single copy of each shifted factor suffices to give simple partial
fractions, including the case of an empty pole set. -/
theorem fixedDivisorBorelPartialFractions_of_cleared (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (den : ℕ+ → LocalizedBorelLoopCohomology F ℂ)
      (root : ℕ+ → LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (∀ k b, Commute b (root k)) →
      (∀ k, den k = localizedLambda F - fixedDivisorBorelLaurentEvaluation F (root k)) →
      (∀ k, IsUnit (den k)) →
      (∀ i j, i ≠ j → ∃ c : ℂ, c ≠ 0 ∧ den i - den j = c • localizedZ F) →
      ∀ (l : List ℕ+) (_ : l.Nodup) (e : ℕ) (x : LocalizedBorelLoopCohomology F ℂ)
        (q : BorelLoopCohomologyRing F ℂ),
        (l.map den).prod * (localizedZ F ^ e * x) = borelLoopToRational F q →
        FixedDivisorBorelPartialFractions F den x := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro den root hr hd hu hdiff l hl e x q hx
  obtain ⟨hc, hm⟩ := fixedDivisorBorelPartialFractions_numerator F den root hr hd hu q
  refine mem_of_commuting_poles_cleared (K := ℂ) (FixedDivisorBorelPartialFractions F den)
    (localizedZ F) (borelLoopToRational F q) den ?_
    (fixedDivisorBorelPartialFractions_smul F den) ?_ hu ?_ hdiff ?_ hc ?_ l hl e x hx
  · intro a b ha hb
    have h := fixedDivisorBorelPartialFractions_smul F den (-1) b hb
    have hn : (-1 : ℂ) • b = -b := neg_one_smul ℂ b
    have hb' := (congrArg (FixedDivisorBorelPartialFractions F den) hn).mp h
    rw [sub_eq_add_neg]
    exact fixedDivisorBorelPartialFractions_add F den a (-b) ha hb'
  · intro a ha
    have h := fixedDivisorBorelPartialFractions_ev_mul F den (LaurentPolynomial.T (-1)) _ ha
    rw [fixedDivisorBorelLaurentEvaluation_T_neg_one, ← mul_assoc,
      Ring.inverse_mul_cancel _ (isUnit_localizedZ F), one_mul] at h
    exact h
  · intro i j
    have hlam (a : LocalizedBorelLoopCohomology F ℂ) : Commute (localizedLambda F) a := by
      rw [localizedLambda_def]
      exact Algebra.commutes _ _
    rw [hd i, hd j]
    exact (hlam _).sub_left ((hlam _).symm.sub_right
      ((hr j (root i)).map (fixedDivisorBorelLaurentEvaluation F)))
  · have h := fixedDivisorBorelPartialFractions_of_polynomial F den 0 1
    rw [map_one, pow_zero, mul_one] at h
    simpa only [mul_one] using hm 1 h
  · intro i
    have h := fixedDivisorBorelPartialFractions_of_pole F den i 1 (hu i)
    rw [map_one, one_mul] at h
    exact hm _ h

end HodgeAtoms
