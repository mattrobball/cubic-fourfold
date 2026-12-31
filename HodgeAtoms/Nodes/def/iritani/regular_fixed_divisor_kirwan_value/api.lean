module

public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
import all HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Unfold `RegularFixedDivisorKirwanValue` into a central denominator polynomial and a
numerator polynomial, regular both in localized Borel cohomology and after substitution. -/
theorem regularFixedDivisorKirwanValue_def (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (point : Subalgebra.center ℂ A) (v : LocalizedBorelLoopCohomology F ℂ) (w : A),
      RegularFixedDivisorKirwanValue F point v w ↔
        ∃ (s : Polynomial (Subalgebra.center ℂ A)) (p : Polynomial A),
          IsUnit ((s.map (Subalgebra.center ℂ A).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) ∧
          IsUnit ((s.map (Subalgebra.center ℂ A).val.toRingHom).eval point.val) ∧
          (s.map (Subalgebra.center ℂ A).val.toRingHom).eval₂
              (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * v =
            p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) ∧
          (s.map (Subalgebra.center ℂ A).val.toRingHom).eval point.val * w =
            p.eval point.val := by
  dsimp only
  intro point v w
  rfl

/-- A regular fixed-divisor Kirwan value multiplied by the evaluation of any polynomial
(with coefficients in the Laurent ring) at `λ` is again regular, with value the
substituted polynomial times the old value. The same central denominator works, with
numerator multiplied by the polynomial; centrality of `λ`, of the substitution point in
the Laurent ring, and of the denominator coefficients makes the evaluations
multiplicative. -/
theorem regularFixedDivisorKirwanValue_eval₂_mul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (point : Subalgebra.center ℂ A) {v : LocalizedBorelLoopCohomology F ℂ} {w : A}
      (q : Polynomial A), RegularFixedDivisorKirwanValue F point v w →
      RegularFixedDivisorKirwanValue F point
        (q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * v)
        (q.eval point.val * w) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro A point v w q h
  obtain ⟨s, p, h1, h2, h3, h4⟩ :=
    (regularFixedDivisorKirwanValue_def F point v w).mp h
  -- λ is central in localized Borel cohomology, being an algebraMap image.
  have hevLam : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
    intro a
    have hcel : Commute (algebraMap (MvPolynomial Bool ℂ)
        (LocalizedBorelLoopCohomology F ℂ) (MvPolynomial.X true))
        (fixedDivisorBorelLaurentEvaluation F a) :=
      Algebra.commutes _ _
    rw [← localizedLambda_def] at hcel
    exact hcel.symm
  -- The substitution point is central in the Laurent ring.
  have hptc : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ), Commute a point.val := by
    intro a
    exact Subalgebra.mem_center_iff.mp point.property a
  -- The denominator, whose coefficients lie in the center, commutes with q.
  have hden_coeff : ∀ (k : ℕ) (a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      Commute ((s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).coeff k) a := by
    intro k a
    have hcoeff : (s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).coeff k =
        ((s.coeff k : Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :
          LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := by
      simp [Polynomial.coeff_map]
    rw [hcoeff]
    exact (Subalgebra.mem_center_iff.mp (s.coeff k).property a).symm
  have hcommX : ∀ p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      Commute p Polynomial.X := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => exact (Polynomial.X_mul_C a).symm
    | add p₁ p₂ ih1 ih2 => exact ih1.add_left ih2
    | monomial n a _ih =>
      refine Commute.mul_left ?_ ?_
      · exact (Polynomial.X_mul_C a).symm
      · exact (Commute.refl Polynomial.X).pow_left _
  have hdenX : Commute (s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) Polynomial.X :=
    hcommX _
  have hdenC : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      Commute (s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) (Polynomial.C a) := by
    intro a
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
    exact (hden_coeff n a).eq
  have hdenq : (s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * q =
      q * (s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) := by
    have hcomm : Commute (s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) q := by
      induction q using Polynomial.induction_on with
      | C a => exact hdenC a
      | add p₁ p₂ ih1 ih2 => exact ih1.add_right ih2
      | monomial n a _ih => exact (hdenC a).mul_right (hdenX.pow_right _)
    exact hcomm.eq
  apply (regularFixedDivisorKirwanValue_def F point _ _).mpr
  refine ⟨s, q * p, h1, h2, ?_, ?_⟩
  · calc (s.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
        (q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * v)
        = (((s.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * q).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) * v := by
          rw [Polynomial.eval₂_mul_noncomm _ _ (fun k => hevLam (q.coeff k)), mul_assoc]
      _ = (((q * (s.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom))).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) * v := by
        rw [hdenq]
      _ = q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          ((s.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * v) := by
        rw [Polynomial.eval₂_mul_noncomm _ _ (fun k => hevLam _), mul_assoc]
      _ = q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
        rw [h3]
      _ = (q * p).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) :=
        (Polynomial.eval₂_mul_noncomm _ _ (fun k => hevLam (p.coeff k))).symm
  · have heval_mul : ∀ a b : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        (a * b).eval point.val = a.eval point.val * b.eval point.val := by
      intro a b
      exact Polynomial.eval₂_mul_noncomm (RingHom.id _) point.val (fun k => hptc (b.coeff k))
    calc (s.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval point.val *
        (q.eval point.val * w)
        = (((s.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * q).eval
          point.val) * w := by
          rw [heval_mul, mul_assoc]
      _ = ((q * (s.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).eval
          point.val) * w := by
        rw [hdenq]
      _ = q.eval point.val *
          ((s.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval
            point.val * w) := by
        rw [heval_mul, mul_assoc]
      _ = q.eval point.val * p.eval point.val := by
        rw [h4]
      _ = (q * p).eval point.val := (heval_mul q p).symm

/-- Unfolding equivalence for `RegularFixedDivisorKirwanValue`. -/
theorem regularFixedDivisorKirwanValue_iff (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (point : Subalgebra.center ℂ A) (f : LocalizedBorelLoopCohomology F ℂ) (value : A),
      RegularFixedDivisorKirwanValue F point f value ↔
        ∃ (s : Polynomial (Subalgebra.center ℂ A)) (p : Polynomial A),
          let denominator := s.map (Subalgebra.center ℂ A).val.toRingHom
          IsUnit (denominator.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) ∧
          IsUnit (denominator.eval point.val) ∧
          denominator.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * f =
            p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) ∧
          denominator.eval point.val * value = p.eval point.val := by
  intro _ point f value
  exact Iff.rfl

end HodgeAtoms
