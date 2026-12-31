module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
public section
open Polynomial
namespace HodgeAtoms.Stack

/-- An integral endomorphism gives a polynomial certificate for the two-sided
invertibility of its linear pencil after inverting the value of the certificate. -/
theorem bigJFixed_product_polynomial {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (f : Module.End R M) :
    ∃ p : R[X], p.eval 0 = 1 ∧ ∀ l : ℤ, ∃ g : Module.End R M,
      (1 + l • f) * g = p.eval (l : R) • (1 : Module.End R M) ∧
      g * (1 + l • f) = p.eval (l : R) • (1 : Module.End R M) := by
  obtain ⟨p,hp,hf⟩ := LinearMap.exists_monic_and_aeval_eq_zero R f
  refine ⟨p.reverse.comp (-X), by rw [eval_comp, eval_neg, eval_X, neg_zero,
    eval_zero_reverse, hp.leadingCoeff], ?_⟩
  intro l
  rw [eval_comp, eval_neg, eval_X]
  let a : R := -(l : R)
  let b : R[X] := 1 - C a * X
  let I := Ideal.span ({b} : Set R[X])
  let π := Ideal.Quotient.mk I
  let i := π.comp C
  have he : i a * π X = 1 := by
    have h : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [show b = 1 - C a * X from rfl, map_sub, map_one, map_mul, sub_eq_zero] at h
    exact h.symm
  let : Invertible (π X) := ⟨i a, he, (mul_comm _ _).trans he⟩
  have h := eval₂_reverse_mul_pow i (π X) p
  change eval₂ i (i a) p.reverse * π X ^ p.natDegree = eval₂ i (π X) p at h
  rw [eval₂_at_apply, show eval₂ i (π X) p = π p by
    rw [show i = π.comp C from rfl, ← hom_eval₂, eval₂_C_X]] at h
  have hd : b ∣ C (p.reverse.eval a) - p * (C a)^p.natDegree := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
    change π _ = 0
    rw [map_sub, map_mul, map_pow, sub_eq_zero, ← h, mul_assoc, ← mul_pow]
    change i _ = i _ * (π X * i a)^_
    rw [mul_comm (π X), he, one_pow, mul_one]
  obtain ⟨q,hq⟩ := hd
  have hb : aeval f b = 1 + l • f := by
    simp [b, a, zsmul_eq_mul]
  have hs : aeval f (C (p.reverse.eval a) - p * (C a)^p.natDegree) =
      p.reverse.eval a • (1 : Module.End R M) := by
    rw [map_sub, map_mul, hf, zero_mul, sub_zero, aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [hq] at hs
  exact ⟨aeval f q, by rw [← hb, ← map_mul]; exact hs,
    by rw [← hb, ← map_mul, mul_comm]; exact hs⟩
end HodgeAtoms.Stack
