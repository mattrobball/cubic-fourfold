module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.injective
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

public section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- Two fractions with the same numerator equation in an injective image of a polynomial ring have
the same value, when a denominator is central. The evaluations are given as functions. -/
private theorem value_unique_of_injective {A B P : Type*} [Semiring A] [Semiring B] [Semiring P]
    {evB : P → B} {evA : P → A} (hB : ∃ Φ : P →+* B, Function.Injective Φ ∧ ∀ p, Φ p = evB p)
    (hA : ∃ e : P →+* A, ∀ p, e p = evA p) {s₁ s₂ p₁ p₂ : P}
    (hc : ∀ q, s₁ * q = q * s₁) {v : B} {w₁ w₂ : A} (h₁ : IsUnit (evA s₁)) (h₂ : IsUnit (evA s₂))
    (e₁ : evB s₁ * v = evB p₁) (e₂ : evB s₂ * v = evB p₂) (f₁ : evA s₁ * w₁ = evA p₁)
    (f₂ : evA s₂ * w₂ = evA p₂) : w₁ = w₂ := by
  obtain ⟨Φ, hΦ, hΦe⟩ := hB
  obtain ⟨e, he⟩ := hA
  obtain rfl : (fun p => Φ p) = evB := funext hΦe
  obtain rfl : (fun p => e p) = evA := funext he
  dsimp only at h₁ h₂ e₁ e₂ f₁ f₂
  have key : s₂ * p₁ = s₁ * p₂ := hΦ (by
    rw [map_mul, map_mul, ← e₁, ← e₂, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc s₂])
  have h := congrArg e key
  rw [map_mul, map_mul, ← f₁, ← f₂, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hc s₂] at h
  have hu : IsUnit (e (s₂ * s₁)) := by
    rw [map_mul]
    exact h₂.mul h₁
  exact hu.mul_left_cancel h

/-- The sum of two fractions with central denominators. -/
private theorem value_add {A P : Type*} [Semiring A] [Semiring P] {ev : P → A}
    (h : ∃ e : P →+* A, ∀ p, e p = ev p) {s₁ s₂ p₁ p₂ : P} (hc : ∀ q, s₁ * q = q * s₁)
    {w₁ w₂ : A} (h₁ : IsUnit (ev s₁)) (h₂ : IsUnit (ev s₂)) (f₁ : ev s₁ * w₁ = ev p₁)
    (f₂ : ev s₂ * w₂ = ev p₂) :
    IsUnit (ev (s₂ * s₁)) ∧ ev (s₂ * s₁) * (w₁ + w₂) = ev (s₂ * p₁ + s₁ * p₂) := by
  obtain ⟨e, he⟩ := h
  obtain rfl : (fun p => e p) = ev := funext he
  dsimp only at h₁ h₂ f₁ f₂ ⊢
  constructor
  · rw [map_mul]
    exact h₂.mul h₁
  · rw [mul_add, map_add, map_mul e s₂ p₁, map_mul e s₁ p₂, ← f₁, ← f₂, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, hc s₂]

/-- The value of zero is zero. -/
private theorem value_zero {A P : Type*} [Semiring A] [Semiring P] {ev : P → A}
    (h : ∃ e : P →+* A, ∀ p, e p = ev p) : IsUnit (ev 1) ∧ ev 1 * 0 = ev 0 := by
  obtain ⟨e, he⟩ := h
  rw [← he, ← he, map_one, map_zero, mul_zero]
  exact ⟨isUnit_one, rfl⟩

/-- A polynomial with central coefficients commutes with every polynomial. -/
private theorem map_center_mul_comm {A : Type*} [Semiring A] [Algebra ℂ A]
    (s : Polynomial (Subalgebra.center ℂ A)) (q : Polynomial A) :
    s.map (Subalgebra.center ℂ A).val.toRingHom * q =
      q * s.map (Subalgebra.center ℂ A).val.toRingHom := by
  induction s using Polynomial.induction_on' with
  | add s t hs ht => rw [Polynomial.map_add, add_mul, mul_add, hs, ht]
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [add_mul, mul_add, hq, hr]
    | monomial m b =>
      rw [Polynomial.map_monomial, Polynomial.monomial_mul_monomial,
        Polynomial.monomial_mul_monomial, add_comm m n]
      exact congrArg _ (Subalgebra.mem_center_iff.mp a.property b).symm

variable (F : Type) [TopologicalSpace F]

local notation "A[" F "]" => LaurentPolynomial (OrdinaryCohomologyRing F ℂ)

/-- Evaluation of polynomials at `λ` in localized Borel cohomology, as a ring homomorphism. -/
private theorem exists_evaluation :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∃ Φ : Polynomial A[F] →+* LocalizedBorelLoopCohomology F ℂ, Function.Injective Φ ∧
      ∀ p, Φ p = p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have hcomm (a : A[F]) : Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
    have h : Commute (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (MvPolynomial.X true)) (fixedDivisorBorelLaurentEvaluation F a) := Algebra.commutes _ _
    rw [← localizedLambda_def] at h
    exact h.symm
  refine ⟨Polynomial.eval₂RingHom' (fixedDivisorBorelLaurentEvaluation F)
    (localizedLambda F) hcomm, ?_, fun _ => rfl⟩
  intro P Q hPQ
  refine sub_eq_zero.mp (fixedDivisorBorelLaurentEvaluation_eval₂_injective F (P - Q) ?_)
  have h : Polynomial.eval₂RingHom' (fixedDivisorBorelLaurentEvaluation F)
      (localizedLambda F) hcomm (P - Q) = 0 := by
    have h₂ := map_add (Polynomial.eval₂RingHom' (fixedDivisorBorelLaurentEvaluation F)
      (localizedLambda F) hcomm) (P - Q) Q
    rw [sub_add_cancel, hPQ] at h₂
    exact right_eq_add.mp h₂
  exact h

/-- Evaluation of polynomials at `λ`, without the injectivity. -/
private theorem exists_evaluation_only :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∃ Φ : Polynomial A[F] →+* LocalizedBorelLoopCohomology F ℂ,
      ∀ p, Φ p = p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  obtain ⟨Φ, -, hΦ⟩ := exists_evaluation F
  exact ⟨Φ, hΦ⟩

/-- Evaluation at a central point, as a ring homomorphism. -/
private theorem exists_point_evaluation (point : Subalgebra.center ℂ A[F]) :
    ∃ e : Polynomial A[F] →+* A[F], ∀ p, e p = p.eval point.val :=
  ⟨Polynomial.eval₂RingHom' (RingHom.id _) point.val
    fun a => Subalgebra.mem_center_iff.mp point.property a, fun _ => rfl⟩

/-- A class of localized Borel cohomology has at most one regular Kirwan value at a point. -/
@[blueprint "regular_fixed_divisor_kirwan_value_unique"]
theorem regularFixedDivisorKirwanValue_unique :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (point : Subalgebra.center ℂ A[F]) {v : LocalizedBorelLoopCohomology F ℂ} {w w' : A[F]},
      RegularFixedDivisorKirwanValue F point v w → RegularFixedDivisorKirwanValue F point v w' →
        w = w' := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro point v w w' h h'
  obtain ⟨s, p, -, h₂, h₃, h₄⟩ := (regularFixedDivisorKirwanValue_def F point v w).mp h
  obtain ⟨s', p', -, h₂', h₃', h₄'⟩ := (regularFixedDivisorKirwanValue_def F point v w').mp h'
  exact value_unique_of_injective (exists_evaluation F) (exists_point_evaluation F point)
    (map_center_mul_comm s) h₂ h₂' h₃ h₃' h₄ h₄'

/-- Regular Kirwan values at a point add. -/
@[blueprint "regular_fixed_divisor_kirwan_value_add"]
theorem regularFixedDivisorKirwanValue_add :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (point : Subalgebra.center ℂ A[F]) {v v' : LocalizedBorelLoopCohomology F ℂ} {w w' : A[F]},
      RegularFixedDivisorKirwanValue F point v w → RegularFixedDivisorKirwanValue F point v' w' →
        RegularFixedDivisorKirwanValue F point (v + v') (w + w') := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro point v v' w w' h h'
  obtain ⟨s, p, h₁, h₂, h₃, h₄⟩ := (regularFixedDivisorKirwanValue_def F point v w).mp h
  obtain ⟨s', p', h₁', h₂', h₃', h₄'⟩ := (regularFixedDivisorKirwanValue_def F point v' w').mp h'
  obtain ⟨k₁, k₂⟩ := value_add (exists_evaluation_only F) (map_center_mul_comm s) h₁ h₁' h₃ h₃'
  obtain ⟨k₃, k₄⟩ := value_add (exists_point_evaluation F point) (map_center_mul_comm s)
    h₂ h₂' h₄ h₄'
  have hs : (s' * s).map (Subalgebra.center ℂ A[F]).val.toRingHom =
      s'.map (Subalgebra.center ℂ A[F]).val.toRingHom *
        s.map (Subalgebra.center ℂ A[F]).val.toRingHom := Polynomial.map_mul _
  rw [← hs] at k₁ k₂ k₃ k₄
  exact (regularFixedDivisorKirwanValue_def F point _ _).mpr ⟨s' * s, _, k₁, k₃, k₂, k₄⟩

/-- The class zero has the regular Kirwan value zero. -/
@[blueprint "regular_fixed_divisor_kirwan_value_zero"]
theorem regularFixedDivisorKirwanValue_zero :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ point : Subalgebra.center ℂ A[F], RegularFixedDivisorKirwanValue F point 0 0 := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro point
  obtain ⟨k₁, k₂⟩ := value_zero (exists_evaluation_only F)
  obtain ⟨k₃, k₄⟩ := value_zero (exists_point_evaluation F point)
  have hs : (1 : Polynomial (Subalgebra.center ℂ A[F])).map
      (Subalgebra.center ℂ A[F]).val.toRingHom = 1 := Polynomial.map_one _
  rw [← hs] at k₁ k₂ k₃ k₄
  exact (regularFixedDivisorKirwanValue_def F point _ _).mpr ⟨1, 0, k₁, k₃, k₂, k₄⟩

/-- Regular Kirwan values are compatible with complex scalars. -/
@[blueprint "regular_fixed_divisor_kirwan_value_smul"]
theorem regularFixedDivisorKirwanValue_smul :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (point : Subalgebra.center ℂ A[F]) (c : ℂ) {v : LocalizedBorelLoopCohomology F ℂ} {w : A[F]},
      RegularFixedDivisorKirwanValue F point v w →
        RegularFixedDivisorKirwanValue F point (c • v) (c • w) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro point c v w h
  have hev : fixedDivisorBorelLaurentEvaluation F (algebraMap ℂ A[F] c) =
      algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) c :=
    ((fixedDivisorBorelLaurentEvaluation_spec F).1 (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c)).trans
      (AlgHom.commutes _ _)
  have key := regularFixedDivisorKirwanValue_eval₂_mul F point (Polynomial.C (algebraMap ℂ A[F] c)) h
  have hv : (Polynomial.C (algebraMap ℂ A[F] c)).eval₂ (fixedDivisorBorelLaurentEvaluation F)
      (localizedLambda F) * v = c • v :=
    (congrArg (· * v) ((Polynomial.eval₂_C _ _).trans hev)).trans (Algebra.smul_def c v).symm
  have hw : (Polynomial.C (algebraMap ℂ A[F] c)).eval point.val * w = c • w :=
    (congrArg (· * w) Polynomial.eval_C).trans (Algebra.smul_def c w).symm
  exact (congrArg₂ (RegularFixedDivisorKirwanValue F point) hv hw).mp key

end HodgeAtoms
