module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q_lambda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division_expansion
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A finite Laurent sequence on a trivial fixed component needs no shifted poles. -/
theorem base_pole_finite_support (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ a : ℤ → BorelCohomologyRing F ℂ, (Function.support a).Finite →
      ∃ v p c, FixedDivisorBorelPartialFractionPresentation F
          (fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F) v p c ∧
        (∀ j ∈ c.support, (j : ℕ) ≤ 0) ∧ BorelLoopExpansionAtInfinity F ℂ v a := by
  let _ : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let _ : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro a ha
  have ht : ∀ (t : ℂˣ) (x : F), t • x = x := fun _ _ => rfl
  let ev := fixedDivisorBorelLaurentEvaluation F
  let E (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :=
    p.sum (fun n b => ev b * localizedLambda F ^ n)
  let P (b : ℤ → BorelCohomologyRing F ℂ) := ∃ p, BorelLoopExpansionAtInfinity F ℂ (E p) b
  have hadd (b c : ℤ → BorelCohomologyRing F ℂ) (hb : P b) (hc : P c) :
      P (fun i => b i + c i) := by
    obtain ⟨p, hp⟩ := hb
    obtain ⟨q, hq⟩ := hc
    have he : E (p + q) = E p + E q :=
      Polynomial.sum_add_index p q _ (fun i => by simp) (fun i x y => by simp [add_mul])
    exact ⟨p + q, he.symm ▸ borelLoopExpansionAtInfinity_add F ℂ hp hq⟩
  have single (j : ℤ) (x : BorelCohomologyRing F ℂ) :
      P (fun i => if i = j then x else 0) := by
    obtain ⟨q, rfl⟩ := (borelTrivialActionPolynomialEquiv F ht).surjective x
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, ite_add_zero]
      exact hadd _ _ hp hq
    | monomial n x =>
      let b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ) :=
        LaurentPolynomial.C x * LaurentPolynomial.T j
      refine ⟨Polynomial.monomial n b, ?_⟩
      have he : E (Polynomial.monomial n b) = ev b * localizedLambda F ^ n :=
        Polynomial.sum_monomial_index b _ (by simp)
      rw [he, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul (borelTrivialActionPolynomialEquiv F ht),
        map_pow (borelTrivialActionPolynomialEquiv F ht),
        (borelTrivialActionPolynomialEquiv_spec F ht).1,
        (borelTrivialActionPolynomialEquiv_spec F ht).2]
      clear he
      induction n with
      | zero =>
        simp only [pow_zero, mul_one]
        have hs : (fun i => ordinaryToBorelCohomology F ht (b.coeff i)) =
            fun i => if i = j then ordinaryToBorelCohomology F ht x else 0 := by
          funext i
          simp only [b, LaurentPolynomial.coeff_C_mul_T]
          by_cases h : i = j
          · simp [h]
          · simp [h, Ne.symm h]
        rw [← hs]
        exact fixedDivisorBorelLaurentEvaluation_expansion F b
      | succ n ih =>
        have hl := borelLoopExpansionAtInfinity_lambda_mul F ℂ ih
        rw [← localizedLambda_def F] at hl
        have hc (v : LocalizedBorelLoopCohomology F ℂ) :
            localizedLambda F * v = v * localizedLambda F := by
          rw [localizedLambda_def]
          exact Algebra.commutes _ _
        rw [hc, mul_assoc, ← pow_succ] at hl
        have hs (i : ℤ) : borelLambda F ℂ *
            (if i = j then ordinaryToBorelCohomology F ht x * borelLambda F ℂ ^ n else 0) =
            if i = j then ordinaryToBorelCohomology F ht x * borelLambda F ℂ ^ (n + 1) else 0 := by
          by_cases h : i = j
          · rw [ite_eq_left h, ite_eq_left h, borelLambda_comm F ℂ, mul_assoc, pow_succ]
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
        simp only [hs] at hl
        exact hl
  have finite (s : Finset ℤ) : P (fun i => ∑ j ∈ s, if i = j then a j else 0) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      simpa [E] using borelLoopExpansionAtInfinity_zero F ℂ
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact hadd _ _ (single j (a j)) ih
  have hs : (fun i => ∑ j ∈ ha.toFinset, if i = j then a j else 0) = a := by
    funext i
    rw [Finset.sum_ite_eq]
    by_cases h : a i = 0 <;> simp [ha.mem_toFinset, Function.mem_support, h]
  have h := finite ha.toFinset
  rw [hs] at h
  obtain ⟨p, hp⟩ := h
  refine ⟨E p, p, 0, ?_, by simp, hp⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  exact ⟨by simp, by simp [E, ev]⟩

end HodgeAtoms
