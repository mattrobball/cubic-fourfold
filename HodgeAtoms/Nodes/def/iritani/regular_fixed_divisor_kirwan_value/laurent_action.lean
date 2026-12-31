module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Laurent polynomials acting on two-sided sequences

Laurent polynomials over a ring act on two-sided sequences by convolution. The action is a ring
homomorphism to the endomorphisms, so cancellation of a denominator becomes algebra in a ring.
-/

public noncomputable section

open Polynomial

namespace HodgeAtoms

/-- The shift of two-sided sequences. -/
private def seqShift (B : Type*) [Ring B] : Multiplicative ℤ →* AddMonoid.End (ℤ → B) where
  toFun n := { toFun := fun b i => b (i - n.toAdd), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_one' := by
    ext b i
    change b (i - 0) = b i
    rw [sub_zero]
  map_mul' m n := by
    ext b i
    change b (i - (m.toAdd + n.toAdd)) = b (i - m.toAdd - n.toAdd)
    rw [sub_sub]

/-- The action of Laurent polynomials over `H` on two-sided sequences in an `H`-ring. -/
private def laurentAct {H B : Type*} [Ring H] [Ring B] (g : H →+* B) :
    LaurentPolynomial H →+* AddMonoid.End (ℤ → B) :=
  AddMonoidAlgebra.liftNCRingHom ((Module.toAddMonoidEnd B (ℤ → B)).comp g) (seqShift B)
    fun _ _ => rfl

private theorem laurentAct_apply {H B : Type*} [Ring H] [Ring B] (g : H →+* B) (n : ℤ) (h : H)
    (b : ℤ → B) (i : ℤ) :
    laurentAct g (LaurentPolynomial.C h * LaurentPolynomial.T n) b i = g h * b (i - n) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  have h1 : laurentAct g (AddMonoidAlgebra.single n h) =
      (Module.toAddMonoidEnd B (ℤ → B)) (g h) * seqShift B (Multiplicative.ofAdd n) :=
    AddMonoidAlgebra.liftNC_single _ _ _ _
  rw [h1]
  rfl

/-- The action of a Laurent polynomial on the unit sequence is its coefficient sequence. -/
private theorem laurentAct_unit {H : Type*} [Ring H] (w : LaurentPolynomial H) (i : ℤ) :
    laurentAct (RingHom.id H) w (fun i => if i = 0 then 1 else 0) i = w.coeff i := by
  induction w using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← hp, ← hq]
    rfl
  | C_mul_T n h =>
    rw [laurentAct_apply, LaurentPolynomial.coeff_C_mul_T, RingHom.id_apply]
    by_cases hi : n = i
    · rw [ite_eq_left (by omega), ite_eq_left hi, mul_one]
    · rw [ite_eq_right (by omega), ite_eq_right hi, mul_zero]

/-- The action of polynomials over Laurent polynomials on sequences of polynomials. -/
private def polyLaurentAct (H : Type*) [Ring H] :
    (LaurentPolynomial H)[X] →+* AddMonoid.End (ℤ → H[X]) :=
  Polynomial.eval₂RingHom' (laurentAct (Polynomial.C : H →+* H[X]))
    (Module.toAddMonoidEnd H[X] (ℤ → H[X]) X) fun q => by
      induction q using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add]
        exact hp.add_left hq
      | C_mul_T n h =>
        refine AddMonoidHom.ext fun b => funext fun i => ?_
        change laurentAct Polynomial.C (LaurentPolynomial.C h * LaurentPolynomial.T n)
          (fun i => X * b i) i = X * laurentAct Polynomial.C
            (LaurentPolynomial.C h * LaurentPolynomial.T n) b i
        rw [laurentAct_apply, laurentAct_apply, ← mul_assoc, ← mul_assoc, Polynomial.X_mul_C]

private theorem polyLaurentAct_monomial {H : Type*} [Ring H] (k : ℕ) (n : ℤ) (h : H)
    (b : ℤ → H[X]) (i : ℤ) :
    polyLaurentAct H (Polynomial.C (LaurentPolynomial.C h * LaurentPolynomial.T n) * X ^ k) b i =
      Polynomial.C h * X ^ k * b (i - n) := by
  have hX : ∀ (k : ℕ) (b : ℤ → H[X]),
      ((Module.toAddMonoidEnd H[X] (ℤ → H[X]) X) ^ k) b = fun i => X ^ k * b i := by
    intro k b
    rw [← map_pow]
    rfl
  have h1 : polyLaurentAct H
      (Polynomial.C (LaurentPolynomial.C h * LaurentPolynomial.T n) * X ^ k) =
      laurentAct Polynomial.C (LaurentPolynomial.C h * LaurentPolynomial.T n) *
        (Module.toAddMonoidEnd H[X] (ℤ → H[X]) X) ^ k := by
    rw [map_mul, map_pow]
    congr 1
    · exact Polynomial.eval₂_C _ _
    · exact congrArg (· ^ k) (Polynomial.eval₂_X _ _)
  rw [h1]
  change laurentAct Polynomial.C (LaurentPolynomial.C h * LaurentPolynomial.T n)
    (((Module.toAddMonoidEnd H[X] (ℤ → H[X]) X) ^ k) b) i = _
  rw [laurentAct_apply, hX, mul_assoc]

/-- Induction on polynomials over Laurent polynomials. -/
private theorem polyLaurent_induction {H : Type*} [Ring H] {M : (LaurentPolynomial H)[X] → Prop}
    (hadd : ∀ p q, M p → M q → M (p + q))
    (hmon : ∀ (k : ℕ) (n : ℤ) (h : H),
      M (Polynomial.C (LaurentPolynomial.C h * LaurentPolynomial.T n) * X ^ k))
    (Q : (LaurentPolynomial H)[X]) : M Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => exact hadd p q hp hq
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction a using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.C_add, add_mul]
      exact hadd _ _ hp hq
    | C_mul_T n h => exact hmon k n h

/-- The action preserves sequences which vanish above some exponent. -/
private theorem polyLaurentAct_bounded {H : Type*} [Ring H] (Q : (LaurentPolynomial H)[X])
    (b : ℤ → H[X]) (hb : ∃ N : ℤ, ∀ i > N, b i = 0) :
    ∃ N : ℤ, ∀ i > N, polyLaurentAct H Q b i = 0 := by
  induction Q using polyLaurent_induction with
  | hadd p q hp hq =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨M, hM⟩ := hq
    refine ⟨max N M, fun i hi => ?_⟩
    rw [map_add]
    change polyLaurentAct H p b i + polyLaurentAct H q b i = 0
    rw [hN i (lt_of_le_of_lt (le_max_left _ _) hi), hM i (lt_of_le_of_lt (le_max_right _ _) hi),
      add_zero]
  | hmon k n h =>
    obtain ⟨N, hN⟩ := hb
    refine ⟨N + n, fun i hi => ?_⟩
    rw [polyLaurentAct_monomial, hN _ (by omega), mul_zero]

/-- Constant terms of the action. -/
private theorem polyLaurentAct_coeff_zero {H : Type*} [Ring H] (Q : (LaurentPolynomial H)[X])
    (b : ℤ → H[X]) (i : ℤ) :
    (polyLaurentAct H Q b i).coeff 0 =
      laurentAct (RingHom.id H) (Q.coeff 0) (fun i => (b i).coeff 0) i := by
  induction Q using polyLaurent_induction with
  | hadd p q hp hq =>
    rw [map_add, Polynomial.coeff_add, map_add]
    change (polyLaurentAct H p b i + polyLaurentAct H q b i).coeff 0 = _
    rw [Polynomial.coeff_add, hp, hq]
    rfl
  | hmon k n h =>
    rw [polyLaurentAct_monomial, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero]
    rcases k with _ | k
    · rw [pow_zero, pow_zero, Polynomial.coeff_one, Polynomial.coeff_one,
        ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one,
        laurentAct_apply]
      rfl
    · rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, ite_eq_right (Nat.succ_ne_zero k).symm,
        ite_eq_right (Nat.succ_ne_zero k).symm, mul_zero, zero_mul, mul_zero, map_zero]
      rfl

/-- Polynomials over `B = H[X]` lift to polynomials over Laurent polynomials, compatibly with maps
to a common ring and with convolution. -/
private theorem exists_polyLaurent_lift {H B L : Type*} [Ring H] [Ring B] [Ring L]
    (e : H[X] ≃+* B) (θ : (LaurentPolynomial H)[X] →+* L) (β : B[X] →+* L)
    (hC : ∀ h, θ (Polynomial.C (LaurentPolynomial.C h)) =
      β (Polynomial.C (e (Polynomial.C h))))
    (hT : ∀ n : ℕ, θ (Polynomial.C (LaurentPolynomial.T (n : ℤ))) = β (X ^ n))
    (hX : θ X = β (Polynomial.C (e X))) (q : B[X]) :
    ∃ Q : (LaurentPolynomial H)[X], θ Q = β q ∧ ∀ (b : ℤ → H[X]) (i : ℤ),
      e (polyLaurentAct H Q b i) = q.sum fun j c => c * e (b (i - j)) := by
  have hsum : ∀ (p q : B[X]) (b : ℤ → H[X]) (i : ℤ),
      ((p + q).sum fun j c => c * e (b (i - j))) =
        (p.sum fun j c => c * e (b (i - j))) + q.sum fun j c => c * e (b (i - j)) :=
    fun p q b i => Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  have hstep : ∀ p q : B[X],
      (∃ Q : (LaurentPolynomial H)[X], θ Q = β p ∧ ∀ (b : ℤ → H[X]) (i : ℤ),
        e (polyLaurentAct H Q b i) = p.sum fun j c => c * e (b (i - j))) →
      (∃ Q : (LaurentPolynomial H)[X], θ Q = β q ∧ ∀ (b : ℤ → H[X]) (i : ℤ),
        e (polyLaurentAct H Q b i) = q.sum fun j c => c * e (b (i - j))) →
      ∃ Q : (LaurentPolynomial H)[X], θ Q = β (p + q) ∧ ∀ (b : ℤ → H[X]) (i : ℤ),
        e (polyLaurentAct H Q b i) = (p + q).sum fun j c => c * e (b (i - j)) := by
    rintro p q ⟨P, hP1, hP2⟩ ⟨Q, hQ1, hQ2⟩
    refine ⟨P + Q, by rw [map_add, map_add, hP1, hQ1], fun b i => ?_⟩
    rw [hsum, ← hP2, ← hQ2, ← map_add e, map_add]
    rfl
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact hstep p q hp hq
  | monomial n c =>
    obtain ⟨P, rfl⟩ := e.surjective c
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add]
      exact hstep _ _ hp hq
    | monomial k h =>
      refine ⟨Polynomial.C (LaurentPolynomial.C h * LaurentPolynomial.T (n : ℤ)) * X ^ k, ?_, ?_⟩
      · have hL : θ (Polynomial.C (LaurentPolynomial.C h * LaurentPolynomial.T (n : ℤ)) * X ^ k) =
            β (Polynomial.C (e (Polynomial.C h)) * X ^ n * Polynomial.C (e X) ^ k) := by
          rw [map_mul θ, Polynomial.C_mul, map_mul θ, hC, hT, map_pow θ, hX, ← map_pow β,
            ← map_mul β, ← map_mul β]
        have hR : (Polynomial.monomial n) (e ((Polynomial.monomial k) h)) =
            Polynomial.C (e (Polynomial.C h)) * X ^ n * Polynomial.C (e X) ^ k := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul e,
            map_pow e, Polynomial.C_mul, mul_assoc, mul_assoc, ← Polynomial.C_pow,
            Polynomial.X_pow_mul]
        rw [hL, hR]
      · intro b i
        rw [polyLaurentAct_monomial, Polynomial.sum_monomial_index (e ((Polynomial.monomial k) h))
          (fun j c => c * e (b (i - (j : ℤ)))) (zero_mul _), map_mul,
          Polynomial.C_mul_X_pow_eq_monomial]

/-- Suppose `β s * v = β p` with `s` central and cancellable for convolution, that a bounded sequence
`a` satisfies `s * a = p`, and that `θ s' * v = θ p'` for polynomials `s'`, `p'` in the parameter with
Laurent coefficients. If the value of `s'` at zero is a unit and `w` is the quotient of the values of
`p'` and `s'` at zero, then the coefficients of `w` are the values at zero of the terms of `a`. -/
@[blueprint "laurent_quotient_coeff_of_convolution"]
theorem laurentQuotient_coeff_of_convolution {H B L : Type*} [Ring H] [Ring B] [Ring L]
    (e : H[X] ≃+* B) (θ : (LaurentPolynomial H)[X] →+* L) (hθ : ∀ Q, θ Q = 0 → Q = 0)
    (β : B[X] →+* L)
    (hC : ∀ h, θ (Polynomial.C (LaurentPolynomial.C h)) =
      β (Polynomial.C (e (Polynomial.C h))))
    (hT : ∀ n : ℕ, θ (Polynomial.C (LaurentPolynomial.T (n : ℤ))) = β (X ^ n))
    (hX : θ X = β (Polynomial.C (e X)))
    (s p : B[X]) (hs : ∀ x, β s * x = x * β s) (v : L) (hv : β s * v = β p) (a : ℤ → B)
    (ha : ∃ N : ℤ, ∀ i > N, a i = 0)
    (hinj : ∀ b : ℤ → B, (∃ N : ℤ, ∀ i > N, b i = 0) →
      (∀ i : ℤ, s.sum (fun j c => c * b (i - j)) = 0) → ∀ i, b i = 0)
    (hsa : ∀ i : ℤ, s.sum (fun j c => c * a (i - j)) = if 0 ≤ i then p.coeff i.toNat else 0)
    (s' p' : (LaurentPolynomial H)[X]) (h1 : θ s' * v = θ p') (w : LaurentPolynomial H)
    (hu : IsUnit (s'.coeff 0)) (h2 : s'.coeff 0 * w = p'.coeff 0) (z : ℤ) :
    w.coeff z = (e.symm (a z)).coeff 0 := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_polyLaurent_lift e θ β hC hT hX s
  obtain ⟨π, hπ, hπ'⟩ := exists_polyLaurent_lift e θ β hC hT hX p
  let δ : ℤ → H[X] := fun i => if i = 0 then 1 else 0
  let a' : ℤ → H[X] := fun i => e.symm (a i)
  have hinjθ : ∀ P Q, θ P = θ Q → P = Q := fun P Q h =>
    sub_eq_zero.mp (hθ _ (by rw [map_sub, h, sub_self]))
  have hcomm : σ * s' = s' * σ := hinjθ _ _ (by rw [map_mul, map_mul, hσ, hs])
  have hprod : σ * p' = s' * π := hinjθ _ _ (by
    rw [map_mul, map_mul, hσ, hπ, ← h1, ← hv, ← mul_assoc, hs, mul_assoc])
  have hσa : polyLaurentAct H σ a' = polyLaurentAct H π δ := by
    funext i
    refine e.injective ?_
    rw [hσ', hπ']
    simp only [a', RingEquiv.apply_symm_apply]
    rw [hsa]
    have hterm : ∀ j c, c * e (δ (i - (j : ℤ))) = if i = (j : ℤ) then c else 0 := by
      intro j c
      by_cases hj : i = (j : ℤ)
      · rw [ite_eq_left hj, show δ (i - (j : ℤ)) = 1 from ite_eq_left (by omega), map_one, mul_one]
      · rw [ite_eq_right hj, show δ (i - (j : ℤ)) = 0 from ite_eq_right (by omega), map_zero,
          mul_zero]
    simp only [hterm]
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rw [ite_eq_left hi, Int.toNat_natCast, Polynomial.sum_def]
      simp only [Nat.cast_inj]
      rw [Finset.sum_ite_eq]
      split_ifs with hn
      · rfl
      · exact Polynomial.notMem_support_iff.mp hn
    · rw [ite_eq_right hi, Polynomial.sum_def]
      exact (Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)).symm
  have hδ : ∃ N : ℤ, ∀ i > N, δ i = 0 := ⟨0, fun i hi => ite_eq_right (by omega)⟩
  have ha' : ∃ N : ℤ, ∀ i > N, a' i = 0 := by
    obtain ⟨N, hN⟩ := ha
    exact ⟨N, fun i hi => by simp only [a', hN i hi, map_zero]⟩
  have hmain : polyLaurentAct H s' a' = polyLaurentAct H p' δ := by
    have hz : ∀ i, (fun i => e (polyLaurentAct H s' a' i - polyLaurentAct H p' δ i)) i = 0 := by
      refine hinj _ ?_ fun i => ?_
      · obtain ⟨N, hN⟩ := polyLaurentAct_bounded s' a' ha'
        obtain ⟨M, hM⟩ := polyLaurentAct_bounded p' δ hδ
        refine ⟨max N M, fun i hi => ?_⟩
        rw [hN i (lt_of_le_of_lt (le_max_left _ _) hi),
          hM i (lt_of_le_of_lt (le_max_right _ _) hi), sub_zero, map_zero]
      · have hzero : polyLaurentAct H σ (polyLaurentAct H s' a' - polyLaurentAct H p' δ) = 0 := by
          rw [map_sub]
          change (polyLaurentAct H σ * polyLaurentAct H s') a' -
            (polyLaurentAct H σ * polyLaurentAct H p') δ = 0
          rw [← map_mul, ← map_mul, hcomm, hprod, map_mul, map_mul]
          change polyLaurentAct H s' (polyLaurentAct H σ a') -
            polyLaurentAct H s' (polyLaurentAct H π δ) = 0
          rw [hσa, sub_self]
        have h := hσ' (polyLaurentAct H s' a' - polyLaurentAct H p' δ) i
        rw [hzero, Pi.zero_apply, map_zero] at h
        exact h.symm
    funext i
    exact sub_eq_zero.mp (e.injective ((hz i).trans (map_zero e).symm))
  have hval : laurentAct (RingHom.id H) (s'.coeff 0) (fun i => (a' i).coeff 0) =
      laurentAct (RingHom.id H) (s'.coeff 0) (fun i => w.coeff i) := by
    have hδ0 : (fun i => (δ i).coeff 0) = fun i : ℤ => if i = 0 then (1 : H) else 0 := by
      funext i
      by_cases hi : i = 0
      · simp only [δ, hi, if_true, Polynomial.coeff_one]
      · simp only [δ, hi, if_false, Polynomial.coeff_zero]
    have hw : (fun i => w.coeff i) =
        laurentAct (RingHom.id H) w (fun i => if i = 0 then 1 else 0) :=
      funext fun i => (laurentAct_unit w i).symm
    funext i
    rw [← polyLaurentAct_coeff_zero, hmain, polyLaurentAct_coeff_zero, hδ0, hw, ← h2, map_mul]
    rfl
  obtain ⟨u, hu⟩ := hu
  have hcancel : ∀ b : ℤ → H, laurentAct (RingHom.id H) (↑u⁻¹ : LaurentPolynomial H)
      (laurentAct (RingHom.id H) (s'.coeff 0) b) = b := by
    intro b
    change (laurentAct (RingHom.id H) (↑u⁻¹ : LaurentPolynomial H) *
      laurentAct (RingHom.id H) (s'.coeff 0)) b = b
    rw [← map_mul, ← hu, Units.inv_mul, map_one]
    rfl
  have hfin := congrArg (laurentAct (RingHom.id H) (↑u⁻¹ : LaurentPolynomial H)) hval
  rw [hcancel, hcancel] at hfin
  exact (congrFun hfin z).symm

end HodgeAtoms
