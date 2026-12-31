module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.expansion_coefficient
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.iritani_fixed_divisor_pullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- If a localized loop on `Y` expands at infinity, then the regular value at `λ = 0` of its
pullback to a space with trivial action has, in each loop degree, the value at `λ = 0` of the
pulled-back coefficient. -/
@[blueprint "regular_fixed_divisor_kirwan_value_pullback_expansion"]
theorem regularFixedDivisorKirwanValue_coeff_of_pullback_expansion (F : Type) [TopologicalSpace F]
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+* BorelCohomologyRing F ℂ),
      e Polynomial.X = borelLambda F ℂ →
      (∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F (fun _ _ => rfl) a) →
      ∀ (f : C(F, Y)) (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
        (v : LocalizedBorelLoopCohomology Y ℂ)
        (w : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) (a : ℤ → BorelCohomologyRing Y ℂ),
        RegularFixedDivisorKirwanValue F 0 (localizedBorelPullback (R := ℂ) f hf v) w →
          BorelLoopExpansionAtInfinity Y ℂ v a →
          ∀ z, w.coeff z =
            (e.symm (borelCohomologyRingPullback (R := ℂ) f hf (a z))).coeff 0 := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro e heX heC f hf v w a hw ha z
  exact regularFixedDivisorKirwanValue_coeff_of_expansion F e heX heC 0 _ w _ rfl hw
    (borelLoopExpansionAtInfinity_pullback F (fun _ _ => rfl) f hf v a ha) z

/-- If a nonzero integer multiple of `z v` expands at infinity with vanishing coefficient in loop
degree zero, then the regular value at `λ = 0` of the pullback of `v` vanishes in loop degree
`-1`. -/
@[blueprint "regular_fixed_divisor_kirwan_value_pullback_derivative"]
theorem regularFixedDivisorKirwanValue_coeff_neg_one_eq_zero (F : Type) [TopologicalSpace F]
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+* BorelCohomologyRing F ℂ),
      e Polynomial.X = borelLambda F ℂ →
      (∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F (fun _ _ => rfl) a) →
      ∀ (f : C(F, Y)) (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
        (v : LocalizedBorelLoopCohomology Y ℂ)
        (w : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) (a : ℤ → BorelCohomologyRing Y ℂ)
        (n : ℤ), n ≠ 0 →
        RegularFixedDivisorKirwanValue F 0 (localizedBorelPullback (R := ℂ) f hf v) w →
          BorelLoopExpansionAtInfinity Y ℂ (n • (localizedZ Y * v)) a → a 0 = 0 →
          w.coeff (-1) = 0 := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro e heX heC f hf v w a n hn hw ha ha0
  have hz : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) = localizedZ F := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    rw [Nat.cast_one, pow_one] at h
    rw [h, localizedZ_def]
  have hq := regularFixedDivisorKirwanValue_eval₂_mul F 0
    (Polynomial.C (n • LaurentPolynomial.T 1)) hw
  rw [Polynomial.eval₂_C, Polynomial.eval_C, map_zsmul, hz, smul_mul_assoc,
    ← localizedBorelPullback_localizedZ_mul, ← map_zsmul] at hq
  have h0 := regularFixedDivisorKirwanValue_coeff_of_pullback_expansion F e heX heC f hf _ _ a hq ha 0
  have hr : (e.symm (borelCohomologyRingPullback (R := ℂ) f hf (a 0))).coeff 0 = 0 := by
    rw [ha0, map_zero (borelCohomologyRingPullback (R := ℂ) f hf), map_zero e.symm,
      Polynomial.coeff_zero]
  rw [hr, smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul, add_zero] at h0
  have h1 : ((n : ℂ)) • w.coeff (-1) = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    exact h0
  exact (smul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hn)

end HodgeAtoms
