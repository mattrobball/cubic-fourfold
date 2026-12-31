module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Data.Int.Interval

public section

open scoped LaurentPolynomial

namespace HodgeAtoms

/-- If the correlators vanish for large total psi power, then at each degree and bulk monomial
the twisted big J-function has only finitely many powers of the loop variable. -/
theorem twistedBigJCoefficient_finite_support {H D I : Type} [Ring H] [Algebra ℂ H] [Zero D]
    [Fintype I] [LinearOrder I]
    (φ : I → H) (deg : I → ℕ) (φdual : I → H) (e : H[T;T⁻¹])
    (corr : ∀ n : ℕ, D → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (d : D) (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ)
    (hcorr : ∀ n : ℕ, ∃ B : ℤ, ∀ a b, B < ∑ i, (b i : ℤ) → corr n d a b = 0) :
    ∃ S : Finset ℤ, ∀ p ∉ S, twistedBigJCoefficient φ deg φdual e corr d m p = 0 := by
  classical
  obtain ⟨B, hB⟩ := hcorr (m.toMultiset.toList.length + 1)
  refine ⟨Finset.Icc (-(B.toNat + 1 : ℤ))
    (max 1 (((m.support.sup fun a => (ofLex (ofLex a).2).1) : ℕ) : ℤ)), fun p hp => ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
  have h1 : ¬ (d = 0 ∧ m = 0 ∧ p = 1) := by
    rintro ⟨-, -, rfl⟩
    omega
  unfold twistedBigJCoefficient
  dsimp only
  rw [ite_eq_right h1, Finset.sum_eq_zero, zero_add, zero_add]
  · split_ifs with h3
    · rfl
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp0 : p < 0 := by
      by_contra h
      exact h3 (Or.inr (not_lt.mp h))
    rw [descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _ (fun word hword => ?_)]
    · simp
    have hlen : word.length = m.toMultiset.toList.length :=
      (List.mem_permutations.mp (List.mem_toFinset.mp hword)).length_eq
    have key : ∀ k : ℕ, k = m.toMultiset.toList.length → ∀ a b, B < ∑ i, (b i : ℤ) →
        corr (k + 1) d a b = 0 := by
      rintro k rfl
      exact hB
    rw [key _ hlen, mul_zero]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    have hnonneg : (0 : ℤ) ≤ ∑ j : Fin word.length, ((Fin.snoc
        (fun j => (ofLex (ofLex (word.get j)).2).1) (-p - 1).toNat : Fin (word.length + 1) → ℕ)
          j.castSucc : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    omega
  · intro a ha
    refine ite_eq_right ?_
    rintro ⟨-, -, rfl⟩
    have := Finset.le_sup (f := fun a => (ofLex (ofLex a).2).1) ha
    omega

end HodgeAtoms
