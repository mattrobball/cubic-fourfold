module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.cleared_poles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.borel_recurrence
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.partial_fractions_closure

public section

open CategoryTheory

namespace HodgeAtoms

/-- At a fixed divisor, a contact recurrence with each positive shift used
once yields simple poles and no unshifted normal denominator. -/
theorem fixedDivisorBorelPartialFractions_of_normal_recurrence (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (den : ℕ+ → LocalizedBorelLoopCohomology F ℂ) (D : OrdinaryCohomologyRing F ℂ),
      (∀ a, a * D = D * a) → (∀ k, IsUnit (den k)) →
      (∀ k, den k = localizedLambda F -
        fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.C D) +
        (k.val : ℂ) • localizedZ F) →
      ∀ (l : List ℕ+) (_ : l.Nodup) (e : ℕ) (x : LocalizedBorelLoopCohomology F ℂ)
        (a : ℤ → BorelCohomologyRing F ℂ), BorelLoopExpansionAtInfinity F ℂ x a →
        let ν := borelLambda F ℂ - ordinaryToBorelCohomology F (fun _ _ => rfl) D
        let f : ℕ+ → BorelLoopCohomologyRing F ℂ := fun k =>
          Polynomial.C ν + k.val • Polynomial.X
        (∀ i : ℤ, i < 0 → ((l.map f).prod * Polynomial.X ^ e).sum
          (fun j c => ν * c * a (i - j)) = 0) →
        FixedDivisorBorelPartialFractions F den x := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro den D hc hu hd l hl e x a hx ν f h
  obtain ⟨q, hq⟩ := borelLoopToRational_mul_of_normal_recurrence F (fun _ _ => rfl) D
    ((l.map f).prod * Polynomial.X ^ e) hx h
  have hf (k : ℕ+) : borelLoopToRational F (f k) = den k := by
    dsimp only [f, ν]
    rw [hd, map_add, map_nsmul, borelLoopToRational_X, Nat.cast_smul_eq_nsmul,
      map_sub, map_sub, borelLoopToRational_C_lambda, borelLoopToRational_C_ordinary F (fun _ _ => rfl) D,
      (fixedDivisorBorelLaurentEvaluation_spec F).1, embedOrdinaryToLocalized_spec.1]
  have hp (t : List ℕ+) : borelLoopToRational F (t.map f).prod = (t.map den).prod := by
    induction t with
    | nil =>
      simp only [List.map_nil, List.prod_nil]
      simpa only [pow_zero] using borelLoopToRational_pow F Polynomial.X 0
    | cons k t ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        borelLoopToRational_mul, hf, ih]
  rw [borelLoopToRational_mul, hp, borelLoopToRational_pow, borelLoopToRational_X,
    mul_assoc] at hq
  let root : ℕ+ → LaurentPolynomial (OrdinaryCohomologyRing F ℂ) := fun k =>
    LaurentPolynomial.C D - (k.val : ℂ) • LaurentPolynomial.T 1
  refine fixedDivisorBorelPartialFractions_of_cleared F den root ?_ ?_ hu ?_ l hl e x q hq
  · intro k b
    refine Commute.sub_right ?_ ((LaurentPolynomial.commute_T 1 b).symm.smul_right _)
    change b * LaurentPolynomial.C D = LaurentPolynomial.C D * b
    induction b using LaurentPolynomial.induction_on' with
    | add p r h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
    | C_mul_T n c =>
      rw [mul_assoc, (LaurentPolynomial.commute_T n (LaurentPolynomial.C D)).eq,
        ← mul_assoc, ← map_mul, hc c, map_mul, mul_assoc]
  · intro k
    have ht : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) = localizedZ F := by
      simpa using fixedDivisorBorelLaurentEvaluation_T_nat F 1
    dsimp only [root]
    rw [hd, map_sub, fixedDivisorBorelLaurentEvaluation_smul, ht, sub_add]
  · intro i j hij
    refine ⟨(i.val : ℂ) - j.val, sub_ne_zero.mpr (fun h => hij (PNat.eq (Nat.cast_injective h))), ?_⟩
    rw [hd i, hd j, add_sub_add_left_eq_sub]
    exact (sub_smul (i.val : ℂ) (j.val : ℂ) (localizedZ F)).symm

end HodgeAtoms
