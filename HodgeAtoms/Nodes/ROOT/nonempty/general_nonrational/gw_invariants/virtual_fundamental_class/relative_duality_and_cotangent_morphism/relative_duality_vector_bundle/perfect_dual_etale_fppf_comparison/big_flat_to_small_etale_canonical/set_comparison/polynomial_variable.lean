module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

public section

namespace HodgeAtoms.Stack

open MvPolynomial

universe u v w

/-- A polynomial that is additive in doubled variables is additive in its values. -/
theorem aeval_add_of_additive {K : Type w} [CommRing K] {X : Type u} {P : MvPolynomial X K}
    (hadd : aeval (fun h : X => (MvPolynomial.X (Sum.inl h) + MvPolynomial.X (Sum.inr h) : MvPolynomial (X ⊕ X) K)) P =
      MvPolynomial.rename Sum.inl P + MvPolynomial.rename Sum.inr P)
    {A : Type v} [CommRing A] [Algebra K A] (a b : X → A) :
    aeval (fun h => a h + b h) P = aeval a P + aeval b P := by
  have h := congrArg (aeval (Sum.elim a b) : MvPolynomial (X ⊕ X) K →ₐ[K] A) hadd
  rw [comp_aeval_apply, map_add, aeval_rename, aeval_rename] at h
  simpa [Function.comp_def] using h

/-- A polynomial that is multiplicative in doubled variables is multiplicative in its values. -/
theorem aeval_mul_of_multiplicative {K : Type w} [CommRing K] {X : Type u} {P : MvPolynomial X K}
    (hmul : aeval (fun h : X => (MvPolynomial.X (Sum.inl h) * MvPolynomial.X (Sum.inr h) : MvPolynomial (X ⊕ X) K)) P =
      MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr P)
    {A : Type v} [CommRing A] [Algebra K A] (a b : X → A) :
    aeval (fun h => a h * b h) P = aeval a P * aeval b P := by
  have h := congrArg (aeval (Sum.elim a b) : MvPolynomial (X ⊕ X) K →ₐ[K] A) hmul
  rw [comp_aeval_apply, map_mul, aeval_rename, aeval_rename] at h
  simpa [Function.comp_def] using h

/-- A polynomial over a domain of characteristic zero whose evaluation is a ring homomorphism on all families of elements of
all commutative algebras is one of the variables. -/
theorem exists_eq_X_of_additive_of_multiplicative {K : Type w} [CommRing K] [IsDomain K]
    [CharZero K] {X : Type u} (P : MvPolynomial X K)
    (hadd : aeval (fun h : X => (MvPolynomial.X (Sum.inl h) + MvPolynomial.X (Sum.inr h) : MvPolynomial (X ⊕ X) K)) P =
      MvPolynomial.rename Sum.inl P + MvPolynomial.rename Sum.inr P)
    (hmul : aeval (fun h : X => (MvPolynomial.X (Sum.inl h) * MvPolynomial.X (Sum.inr h) : MvPolynomial (X ⊕ X) K)) P =
      MvPolynomial.rename Sum.inl P * MvPolynomial.rename Sum.inr P)
    (hone : aeval (fun _ : X => (1 : MvPolynomial X K)) P = 1) :
    ∃ h : X, P = MvPolynomial.X h := by
  classical
  -- the value at the constant family `1` is `1`
  have h1 : aeval (fun _ : X => (1 : K)) P = 1 := by
    have h := congrArg (aeval (fun _ : X => (1 : K)) : MvPolynomial X K →ₐ[K] K) hone
    rw [comp_aeval_apply] at h
    simpa using h
  have h0' : aeval (fun _ : X => (0 : K)) P = 0 := by
    have h := aeval_add_of_additive hadd (fun _ : X => (0 : K)) (fun _ => 0)
    simpa using h
  -- the values at the indicator functions of the variables of `P` add up to `1`
  have hsum : ∀ s : Finset X, aeval (fun h => ∑ k ∈ s, if h = k then (1 : K) else 0) P =
      ∑ k ∈ s, aeval (fun h => if h = k then (1 : K) else 0) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0'
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [aeval_add_of_additive hadd, ih]
  have hvars : aeval (fun h => ∑ k ∈ P.vars, if h = k then (1 : K) else 0) P = 1 := by
    have h : aeval (fun h => ∑ k ∈ P.vars, if h = k then (1 : K) else 0) P =
        aeval (fun _ : X => (1 : K)) P := by
      refine eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
      simp [hi]
    exact h.trans h1
  rw [hsum] at hvars
  obtain ⟨k, -, hk⟩ : ∃ k ∈ P.vars, aeval (fun h => if h = k then (1 : K) else 0) P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at hvars
    exact zero_ne_one hvars
  have hk1 : aeval (fun h => if h = k then (1 : K) else 0) P = 1 := by
    have h := aeval_mul_of_multiplicative hmul (fun h => if h = k then (1 : K) else 0)
      (fun h => if h = k then (1 : K) else 0)
    have h2 : (fun h => (if h = k then (1 : K) else 0) * (if h = k then (1 : K) else 0)) =
        fun h => if h = k then (1 : K) else 0 := by
      funext h; split_ifs <;> simp
    rw [h2] at h
    exact mul_left_cancel₀ hk (by rw [← h, mul_one])
  -- the same value in an arbitrary ring
  have hkA : aeval (fun h => if h = k then (1 : MvPolynomial X K) else 0) P = 1 := by
    have h := congrArg (algebraMap K (MvPolynomial X K)) hk1
    have h2 := comp_aeval_apply (Algebra.ofId K (MvPolynomial X K)) P
      (f := fun h => if h = k then (1 : K) else 0)
    have h3 : (fun i => (Algebra.ofId K (MvPolynomial X K)) (if i = k then (1 : K) else 0)) =
        fun h => if h = k then (1 : MvPolynomial X K) else 0 := by
      funext i; split_ifs <;> simp
    rw [h3, hk1, map_one] at h2
    exact h2.symm
  -- the value at a constant family is the constant
  have hconst : ∀ t : MvPolynomial X K, aeval (fun _ : X => t) P = t := by
    let Q : Polynomial K := aeval (fun _ : X => (Polynomial.X : Polynomial K)) P
    have hQ : ∀ {A : Type (max u w)} [CommRing A] [Algebra K A] (t : A), Polynomial.aeval t Q = aeval (fun _ : X => t) P := by
      intro A _ _ t
      have h := comp_aeval_apply (Polynomial.aeval t : Polynomial K →ₐ[K] A) P
        (f := fun _ : X => (Polynomial.X : Polynomial K))
      simpa using h
    have hQ' : ∀ t : K, Polynomial.eval t Q = aeval (fun _ : X => t) P := by
      intro t
      have h := comp_aeval_apply (Polynomial.aeval t : Polynomial K →ₐ[K] K) P
        (f := fun _ : X => (Polynomial.X : Polynomial K))
      simpa using h
    have hnat : ∀ n : ℕ, aeval (fun _ : X => (n : K)) P = n := by
      intro n
      induction n with
      | zero => simpa using h0'
      | succ n ih =>
        have h := aeval_add_of_additive hadd (fun _ : X => (n : K)) (fun _ => 1)
        rw [ih, h1] at h
        simpa using h
    have hQX : Q = Polynomial.X := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
      refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := K)))
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_ofPred_eq, Polynomial.eval_X, hQ', hnat]
    intro t
    rw [← hQ t, hQX, Polynomial.aeval_X]
  refine ⟨k, ?_⟩
  have hP : aeval (fun h : X => (MvPolynomial.X h : MvPolynomial X K)) P = P := by
    simpa using aeval_X_left_apply P
  have e1 := aeval_mul_of_multiplicative hmul (fun h : X => (MvPolynomial.X h : MvPolynomial X K))
    (fun h => if h = k then (1 : MvPolynomial X K) else 0)
  have e2 := aeval_mul_of_multiplicative hmul (fun _ : X => (MvPolynomial.X k : MvPolynomial X K))
    (fun h => if h = k then (1 : MvPolynomial X K) else 0)
  have e3 : (fun h : X => (MvPolynomial.X h : MvPolynomial X K) *
      (if h = k then (1 : MvPolynomial X K) else 0)) =
      fun h => MvPolynomial.X k * (if h = k then (1 : MvPolynomial X K) else 0) := by
    funext h
    split_ifs with hh
    · rw [hh]
    · simp
  rw [e3, e2, hkA, mul_one, mul_one, hconst, hP] at e1
  exact e1.symm

end HodgeAtoms.Stack
