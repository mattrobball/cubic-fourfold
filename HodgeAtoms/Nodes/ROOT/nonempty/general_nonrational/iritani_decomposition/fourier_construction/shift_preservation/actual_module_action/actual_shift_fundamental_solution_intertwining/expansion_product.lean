module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Lemmas

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- Clear a left denominator in the Cauchy product of two series in inverse powers. -/
theorem polynomial_nonpos_conv_left {A : Type*} [Semiring A] (s p : Polynomial A)
    (x y : ℕ → A)
    (hx : ∀ i : ℤ, s.sum (fun j c => c * (if i - j ≤ 0 then x (-(i-j)).toNat else 0)) =
      if 0 ≤ i then p.coeff i.toNat else 0) (i : ℤ) :
    s.sum (fun j c => c * (if i - j ≤ 0 then
      ∑ k ∈ Finset.range ((-(i-j)).toNat + 1), x k * y ((-(i-j)).toNat - k) else 0)) =
    p.sum (fun j c => c * (if i - j ≤ 0 then y (-(i-j)).toNat else 0)) := by
  let M := s.natDegree + p.natDegree + (-i).toNat + 1
  let a (z : ℤ) := if z ≤ 0 then x (-z).toNat else 0
  let b (z : ℤ) := if z ≤ 0 then y (-z).toNat else 0
  have step (j : ℕ) (hj : j ∈ Finset.range (s.natDegree + 1)) :
      (if i - j ≤ 0 then
        ∑ k ∈ Finset.range ((-(i-j)).toNat + 1), x k * y ((-(i-j)).toNat - k) else 0) =
      ∑ k ∈ Finset.range M, a (i + k - j) * y k := by
    have := Finset.mem_range.mp hj
    split
    · rw [← Finset.sum_range_reflect]
      refine Eq.trans (Finset.sum_congr (rfl : Finset.range ((-(i-j)).toNat + 1) = _) (g := fun k : ℕ => a (i + k - j) * y k) ?_)
        (Finset.sum_subset (Finset.range_mono (by unfold M; omega)) ?_)
      · intro k hk
        have := Finset.mem_range.mp hk
        unfold a
        rw [ite_eq_left (by omega)]
        congr 2 <;> omega
      · intro k _ hk
        simp only [Finset.mem_range] at hk
        rw [show a (i + k - j) = 0 from ite_eq_right (by omega), zero_mul]
    · symm
      apply Finset.sum_eq_zero
      intro k _
      rw [show a (i + k - j) = 0 from ite_eq_right (by omega), zero_mul]
  have range (r : Polynomial A) (g : ℕ → A) :
      r.sum (fun j c => c * g j) = ∑ j ∈ Finset.range (r.natDegree+1), r.coeff j * g j :=
    Polynomial.sum_over_range' r (f := fun j c => c * g j) (fun _ => zero_mul _) _ (Nat.lt_succ_self _)
  rw [range s (fun j => if i - j ≤ 0 then
      ∑ k ∈ Finset.range ((-(i-j)).toNat + 1), x k * y ((-(i-j)).toNat - k) else 0)]
  rw [Finset.sum_congr rfl (fun j hj => congrArg (s.coeff j * ·) (step j hj))]
  simp_rw [
    Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have aux (k : ℕ) :
      (∑ j ∈ Finset.range (s.natDegree+1), s.coeff j * a (i + k - j)) =
        if 0 ≤ i + k then p.coeff (i+k).toNat else 0 := by
    rw [← hx, range s (fun j => a (i + k - j))]
  simp_rw [← Finset.sum_mul, aux]
  rw [range p (fun j => b (i-j))]
  have eq (k : ℕ) (hk : 0 ≤ i + k) :
      (if 0 ≤ i + k then p.coeff (i+k).toNat else 0) * y k =
        p.coeff (i+k).toNat * b (i - ((i+k).toNat : ℤ)) := by
    unfold b
    rw [ite_eq_left hk, ite_eq_left (by omega), show (-(i - ((i+k).toNat : ℤ))).toNat = k by omega]
  refine Finset.sum_bij_ne_zero (fun k _ _ => (i+k).toNat) ?_ ?_ ?_ ?_
  · intro k _ h
    apply Finset.mem_range.mpr
    by_contra! hh
    apply h
    split
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · exact zero_mul _
  · intro k _ hk l _ hl he
    have h₁ : 0 ≤ i+k := by by_contra hn; exact hk (by rw [ite_eq_right hn, zero_mul])
    have h₂ : 0 ≤ i+l := by by_contra hn; exact hl (by rw [ite_eq_right hn, zero_mul])
    omega
  · intro j hj h
    have := Finset.mem_range.mp hj
    have hle : i - j ≤ 0 := by
      by_contra hh
      exact h (by unfold b; rw [ite_eq_right hh, mul_zero])
    let k := (-(i-j)).toNat
    have e : (i+k).toNat = j := by unfold k; omega
    refine ⟨k, Finset.mem_range.mpr (by unfold M k; omega), ?_, e⟩
    rw [eq k (by unfold k; omega), e]
    exact h
  · intro k _ hk
    apply eq
    by_contra hn
    exact hk (by rw [ite_eq_right hn, zero_mul])

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (R : Type) [CommRing R]
local notation "M" => MvPolynomial Bool R
local notation "P" => BorelLoopCohomologyRing Y R

/-- A scalar denominator commutes through a polynomial left factor in a convolution. -/
theorem borelLoop_nonpos_conv_right (t : M) (p q : P)
    (b : ℤ → BorelCohomologyRing Y R)
    (hb : ∀ i : ℤ, (algebraMap M P t).sum (fun j c => c * b (i-j)) =
      if 0 ≤ i then q.coeff i.toNat else 0) (i : ℤ) :
    (algebraMap M P t).sum (fun j c => c * p.sum (fun k d => d * b (i-j-k))) =
      if 0 ≤ i then (p*q).coeff i.toNat else 0 := by
  have h (j k : ℕ) :
      (algebraMap M P t).coeff j * (p.coeff k * b (i-j-k)) =
        p.coeff k * ((algebraMap M P t).coeff j * b (i-k-j)) := by
    rw [← mul_assoc, borelLoopExpansionAtInfinity_coeff_comm, mul_assoc, sub_right_comm]
  simp only [Polynomial.sum, Finset.mul_sum, h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change p.sum (fun k d => d * (algebraMap M P t).sum (fun j c => c * b (i-k-j))) = _
  simp_rw [hb]
  split
  · rw [borelLoopExpansionAtInfinity_coeff_conv, Int.toNat_of_nonneg (by assumption)]
  · apply Finset.sum_eq_zero
    intro k _
    dsimp only
    rw [ite_eq_right (by omega), mul_zero]

/-- The product of two localized loops with only nonpositive powers has the ordered
Cauchy product as its expansion at infinity. -/
theorem borelLoopExpansionAtInfinity_mul_nonpos
    {u v : LocalizedBorelLoopCohomology Y R} (x y : ℕ → BorelCohomologyRing Y R)
    (hu : BorelLoopExpansionAtInfinity Y R u (fun i => if i ≤ 0 then x (-i).toNat else 0))
    (hv : BorelLoopExpansionAtInfinity Y R v (fun i => if i ≤ 0 then y (-i).toNat else 0)) :
    BorelLoopExpansionAtInfinity Y R (u*v) (fun i => if i ≤ 0 then
      ∑ j ∈ Finset.range ((-i).toNat+1), x j * y ((-i).toNat-j) else 0) := by
  obtain ⟨_,s,p,hs,eu,hx⟩ := (borelLoopExpansionAtInfinity_iff Y R _ _).mp hu
  obtain ⟨_,t,q,ht,ev,hy⟩ := (borelLoopExpansionAtInfinity_iff Y R _ _).mp hv
  refine (borelLoopExpansionAtInfinity_iff Y R _ _).mpr
    ⟨⟨0, fun i hi => ite_eq_right (by omega)⟩, s*t, p*q, ?_, ?_, ?_⟩
  · intro b hb hzero
    refine hs b hb (fun i => ?_)
    exact ht _ (borelLoopExpansionAtInfinity_conv_bounded Y R _ _ hb)
      (fun k => (borelLoopExpansionAtInfinity_conv_assoc Y R s t b k).symm.trans (hzero k)) i
  · rw [eu, ev, Algebra.TensorProduct.tmul_mul_tmul, Localization.mk_mul, one_mul]
  · intro i
    rw [Submonoid.coe_mul, borelLoopExpansionAtInfinity_conv_assoc Y R s t
      (fun z => if z ≤ 0 then ∑ j ∈ Finset.range ((-z).toNat+1), x j * y ((-z).toNat-j) else 0)]
    simp only [polynomial_nonpos_conv_left _ p x y hx]
    exact borelLoop_nonpos_conv_right Y R t.val p q (fun z => if z ≤ 0 then y (-z).toNat else 0) hy i

end HodgeAtoms
