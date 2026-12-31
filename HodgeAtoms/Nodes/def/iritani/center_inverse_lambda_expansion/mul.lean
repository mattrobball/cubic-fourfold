module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_linear

public section

namespace HodgeAtoms

/-- Multiplication by `λ` moves the coefficients of the expansion at `1 / λ = 0` by one: if `f`
has the expansion `e`, then `λ f` has the expansion whose coefficient at `n` is `e` at `n + 1`. -/
@[blueprint "center_inverse_lambda_expansion.lambda_mul"]
theorem centerInverseLambdaExpansion_lambda_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x : LocalizedBorelLoopCohomology F ℂ)
      (e e' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ n, e'.coeff n = e.coeff (n + 1)) → CenterInverseLambdaExpansion F x e →
      CenterInverseLambdaExpansion F (localizedLambda F * x) e' := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x e e' he h
  obtain ⟨s, p, hlead, hunit, hval, hcoeff⟩ := (centerInverseLambdaExpansion_iff F x e).mp h
  have hcomm : ∀ y : LocalizedBorelLoopCohomology F ℂ,
      y * localizedLambda F = localizedLambda F * y := by
    intro y
    rw [localizedLambda_def]
    exact (Algebra.commutes (MvPolynomial.X true) y).symm
  refine (centerInverseLambdaExpansion_iff F _ e').mpr ⟨s, p * Polynomial.X, hlead, hunit, ?_, ?_⟩
  · refine Eq.trans ?_ (Polynomial.eval₂_mul_X _ _).symm
    rw [← hval, ← mul_assoc, hcomm, mul_assoc, hcomm]
  · intro n
    have h1 := hcoeff (n + 1)
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h1.trans ?_)
    · beta_reduce
      rw [he, add_right_comm]
    · rcases lt_trichotomy n 0 with hn | hn | hn
      · rw [ite_eq_left (by omega), ite_eq_left hn.le,
          show (-n).toNat = (-(n + 1)).toNat + 1 by omega, Polynomial.coeff_mul_X]
      · subst hn
        rw [ite_eq_right (by omega), ite_eq_left le_rfl]
        simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Multiplication by a class free of `λ` multiplies every coefficient of the expansion at
`1 / λ = 0`: if `f` has the expansion `e`, then the value of a Laurent polynomial `b` in `z` times
`f` has the expansion with coefficients `b e_n`. -/
@[blueprint "center_inverse_lambda_expansion.laurent_mul"]
theorem centerInverseLambdaExpansion_laurent_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (b : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
      (x : LocalizedBorelLoopCohomology F ℂ)
      (e e' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ n, e'.coeff n = b * e.coeff n) → CenterInverseLambdaExpansion F x e →
      CenterInverseLambdaExpansion F (fixedDivisorBorelLaurentEvaluation F b * x) e' := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro b x e e' he h
  obtain ⟨s, p, hlead, hunit, hval, hcoeff⟩ := (centerInverseLambdaExpansion_iff F x e).mp h
  have hf : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
    intro a
    rw [localizedLambda_def]
    exact (Algebra.commutes (MvPolynomial.X true) (fixedDivisorBorelLaurentEvaluation F a)).symm
  have hmul : ∀ q₁ q₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (q₁ * q₂).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        q₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          q₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
    intro q₁ q₂
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf (q₁ * q₂),
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₁,
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₂, map_mul]
  -- the denominator has central coefficients
  have hcen : ∀ k, (s.map (Subalgebra.center ℂ
      (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).coeff k * b =
      b * (s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).coeff k := by
    intro k
    rw [Polynomial.coeff_map]
    exact (Subalgebra.mem_center_iff.mp (s.coeff k).property b).symm
  have hden : s.map (Subalgebra.center ℂ
      (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom * Polynomial.C b =
      Polynomial.C b * s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom := by
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, hcen]
  refine (centerInverseLambdaExpansion_iff F _ e').mpr ⟨s, Polynomial.C b * p, hlead, hunit, ?_, ?_⟩
  · have h1 := congrArg (fun q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) =>
      q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) hden
    beta_reduce at h1
    rw [hmul, hmul, Polynomial.eval₂_C] at h1
    refine Eq.trans ?_ (hmul (Polynomial.C b) p).symm
    rw [Polynomial.eval₂_C, ← hval, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * x) h1
  · intro n
    have h1 := congrArg (b * ·) (hcoeff n)
    beta_reduce at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · rw [Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he, ← mul_assoc, hcen, mul_assoc]
    · by_cases hn : n ≤ 0
      · rw [ite_eq_left hn, ite_eq_left hn, Polynomial.coeff_C_mul]
      · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

/-- Expansions at `1 / λ = 0` add, with a complex scalar on the second one. -/
@[blueprint "center_inverse_lambda_expansion.add_smul"]
theorem centerInverseLambdaExpansion_add_smul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x y : LocalizedBorelLoopCohomology F ℂ)
      (e e' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (c : ℂ),
      CenterInverseLambdaExpansion F x e → CenterInverseLambdaExpansion F y e' →
      CenterInverseLambdaExpansion F (x + c • y) (e + c • e') := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x y e e' c hx hy
  have h := centerInverseLambdaExpansion_finsuppSum F 1
    (Finsupp.single 0 (Polynomial.monomial 0 1 + Polynomial.monomial 1 c))
    (fun _ n => if n = 0 then x else y) (fun _ n => if n = 0 then e else e')
    (fun _ n => match n with
      | 0 => hx
      | _ + 1 => hy)
  have hsum : ∀ {M : Type} [AddCommMonoid M] [Module ℂ M] (a b : M),
      ((Finsupp.single (0 : Fin 1) (Polynomial.monomial 0 1 + Polynomial.monomial 1 c)).sum
        fun _ p => p.sum fun n t => t • (if n = 0 then a else b)) = a + c • b := by
    intro M _ _ a b
    rw [Finsupp.sum_single_index (by simp), Polynomial.sum_add_index _ _ _ (by simp)
      (fun n s t => add_smul s t _), Polynomial.sum_monomial_index _ _ (by simp),
      Polynomial.sum_monomial_index _ _ (by simp)]
    simp
  exact Eq.mp (congrArg₂ (CenterInverseLambdaExpansion F) (hsum x y) (hsum e e')) h

end HodgeAtoms
