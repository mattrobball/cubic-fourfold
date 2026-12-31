module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

public section

namespace HodgeAtoms

/-- Assemble a conjugation identity for a block matrix from the identities for
one base block and a family of center blocks. The row indices of the center
are ordered by cohomological degree before the copy index. -/
theorem conjugation_of_degree_blocks
    {X J R : Type} {Z : ℕ → Type} [Fintype X] [Fintype J]
    [Fintype (Σ q, Z q)] [Fintype (X ⊕ (Σ q, J × Z q))]
    [DecidableEq X] [DecidableEq J] [DecidableEq (Σ q, Z q)]
    [DecidableEq (X ⊕ (Σ q, J × Z q))] [Semiring R] (P : R → R → Prop) (hz : P 0 0)
    (TX TXi A : Matrix X X R)
    (TZ TZi : Matrix (Σ q, Z q) (Σ q, Z q) R)
    (B : J → Matrix (Σ q, Z q) (Σ q, Z q) R)
    (T Ti M : Matrix (X ⊕ (Σ q, J × Z q)) (X ⊕ (Σ q, J × Z q)) R) :
    let K := X ⊕ (Σ q, J × Z q)
    let block (a : Matrix X X R) (b : J → Matrix (Σ q, Z q) (Σ q, Z q) R) :
        Matrix K K R := Matrix.of fun i j => match i, j with
      | .inl c, .inl d => a c d
      | .inr ⟨q, l, c⟩, .inr ⟨q', k, d⟩ => if l = k then b l ⟨q,c⟩ ⟨q',d⟩ else 0
      | _, _ => 0
    T = block TX (fun _ => TZ) → M = block A B →
    T * Ti = 1 → TXi * TX = 1 → TZi * TZ = 1 →
    (∀ i j, P (A i j) ((TX * A * TXi) i j)) →
    (∀ l i j, P (B l i j) ((TZ * B l * TZi) i j)) →
    ∀ i j, P (M i j) ((T * M * Ti) i j) := by
  intro K block hT hM hTi hX hZ hx hb
  let E : (X ⊕ (J × (Σ q, Z q))) ≃ K :=
    Equiv.sumCongr (Equiv.refl _) {
      toFun := fun i => ⟨i.2.1, i.1, i.2.2⟩
      invFun := fun i => (i.2.1, ⟨i.1, i.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hs (f : K → R) : ∑ i, f i = (∑ i : X, f (.inl i)) +
      ∑ l : J, ∑ i : Σ q, Z q, f (.inr ⟨i.1,l,i.2⟩) := by
    rw [← Fintype.sum_equiv E (fun i => f (E i)) f (fun _ => rfl),
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hmul (a c : Matrix X X R) (b d : J → Matrix (Σ q, Z q) (Σ q, Z q) R) :
      block a b * block c d = block (a * c) (fun l => b l * d l) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, hs]
    rcases i with i | ⟨q,l,i⟩ <;> rcases j with j | ⟨t,k,j⟩
    · simp [block, Matrix.mul_apply]
    · simp [block]
    · simp [block]
    · simp only [block, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single l]
      · by_cases h : l = k
        · subst k
          simp [Matrix.mul_apply]
        · simp [h]
      · intro m _ hm
        simp [Ne.symm hm]
      · simp
  let C := block (TX * A * TXi) (fun l => TZ * B l * TZi)
  have hC : C * T = T * M := by
    rw [hT, hM]
    unfold C
    rw [hmul, hmul, mul_assoc _ TXi, hX, mul_one]
    simp only [mul_assoc _ TZi, hZ, mul_one]
  have he : T * M * Ti = C := by rw [← hC, mul_assoc, hTi, mul_one]
  rw [he, hM]
  rintro (i | ⟨q,l,i⟩) (j | ⟨t,k,j⟩)
  · exact hx i j
  · exact hz
  · exact hz
  · by_cases h : l = k
    · subst k
      simpa only [C, block, Matrix.of_apply, ite_true] using hb l ⟨q,i⟩ ⟨t,j⟩
    · simpa only [C, block, Matrix.of_apply, ite_eq_right h] using hz

end HodgeAtoms
