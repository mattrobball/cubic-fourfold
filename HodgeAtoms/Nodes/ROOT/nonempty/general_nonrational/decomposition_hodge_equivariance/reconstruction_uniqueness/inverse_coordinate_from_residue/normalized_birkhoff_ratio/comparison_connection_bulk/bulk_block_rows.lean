module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open scoped BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

/-- The block diagonal matrix with one base block and one block for each center branch. -/
local notation "Blk(" A "," B ")" => Matrix.fromBlocks A 0 0
  ((Matrix.blockDiagonal B).submatrix (fun x => (⟨x.1, x.2.2⟩, x.2.1)) fun x => (⟨x.1, x.2.2⟩, x.2.1))

/-- A base row of a block diagonal matrix acts through the base block. -/
@[blueprint "HodgeAtoms.bulkBlock_mul_inl"]
theorem bulkBlock_mul_inl {R IX T J : Type} {ιZ : ℕ → Type} [NonUnitalNonAssocSemiring R]
    [DecidableEq T] [Fintype IX] [Fintype (IX ⊕ (Σ q, T × ιZ q))]
    (AX : Matrix IX IX R) (AZ : T → Matrix (Σ q, ιZ q) (Σ q, ιZ q) R)
    (U : Matrix (IX ⊕ (Σ q, T × ιZ q)) J R) (i : IX) (j : J) :
    ((Blk(AX, AZ) : Matrix (IX ⊕ (Σ q, T × ιZ q)) (IX ⊕ (Σ q, T × ιZ q)) R) * U) (.inl i) j =
      ∑ i', AX i i' * U (.inl i') j := by
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (fun i' => (Sum.inl i' : IX ⊕ (Σ q, T × ιZ q)))
    Sum.inl_injective _ _ ?_ fun i' => rfl
  rintro (x | x) hx
  · exact (hx ⟨x, rfl⟩).elim
  · exact zero_mul _

/-- A row of a center branch of a block diagonal matrix acts through the block of that branch. -/
@[blueprint "HodgeAtoms.bulkBlock_mul_inr"]
theorem bulkBlock_mul_inr {R IX T J : Type} {ιZ : ℕ → Type} [NonUnitalNonAssocSemiring R]
    [DecidableEq T] [Fintype (Σ q, ιZ q)] [Fintype (IX ⊕ (Σ q, T × ιZ q))]
    (AX : Matrix IX IX R) (AZ : T → Matrix (Σ q, ιZ q) (Σ q, ιZ q) R)
    (U : Matrix (IX ⊕ (Σ q, T × ιZ q)) J R) (t : T) (i : Σ q, ιZ q) (j : J) :
    ((Blk(AX, AZ) : Matrix (IX ⊕ (Σ q, T × ιZ q)) (IX ⊕ (Σ q, T × ιZ q)) R) * U)
        (.inr ⟨i.1, t, i.2⟩) j =
      ∑ i', AZ t i i' * U (.inr ⟨i'.1, t, i'.2⟩) j := by
  rw [Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective
    (fun i' : Σ q, ιZ q => (Sum.inr ⟨i'.1, t, i'.2⟩ : IX ⊕ (Σ q, T × ιZ q))) ?_ _ _ ?_ fun i' => ?_
  · intro x y hxy
    exact congrArg (fun z : Σ q, T × ιZ q => (⟨z.1, z.2.2⟩ : Σ q, ιZ q)) (Sum.inr.inj hxy)
  · rintro (x | ⟨q, s, z⟩) hx
    · exact zero_mul _
    · have hts : t ≠ s := fun hts => hx ⟨⟨q, z⟩, by rw [hts]⟩
      rw [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, Matrix.blockDiagonal_apply_ne _ _ _ hts,
        zero_mul]
  · rw [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, Matrix.blockDiagonal_apply_eq]

/-- A base row of a matrix plus a product with a block diagonal matrix. -/
@[blueprint "HodgeAtoms.bulkBlock_add_mul_inl"]
theorem bulkBlock_add_mul_inl {R IX T J : Type} {ιZ : ℕ → Type} [NonUnitalNonAssocSemiring R]
    [DecidableEq T] [Fintype IX] [Fintype (IX ⊕ (Σ q, T × ιZ q))]
    (A U : Matrix (IX ⊕ (Σ q, T × ιZ q)) J R)
    (Q : Matrix (IX ⊕ (Σ q, T × ιZ q)) (IX ⊕ (Σ q, T × ιZ q)) R)
    (AX : Matrix IX IX R) (AZ : T → Matrix (Σ q, ιZ q) (Σ q, ιZ q) R) (hQ : Q = Blk(AX, AZ))
    (i : IX) (j : J) :
    (A + Q * U) (.inl i) j = A (.inl i) j + ∑ i', AX i i' * U (.inl i') j := by
  rw [Matrix.add_apply, hQ, bulkBlock_mul_inl]

/-- A row of a center branch of a matrix plus a product with a block diagonal matrix. -/
@[blueprint "HodgeAtoms.bulkBlock_add_mul_inr"]
theorem bulkBlock_add_mul_inr {R IX T J : Type} {ιZ : ℕ → Type} [NonUnitalNonAssocSemiring R]
    [DecidableEq T] [Fintype (Σ q, ιZ q)] [Fintype (IX ⊕ (Σ q, T × ιZ q))]
    (A U : Matrix (IX ⊕ (Σ q, T × ιZ q)) J R)
    (Q : Matrix (IX ⊕ (Σ q, T × ιZ q)) (IX ⊕ (Σ q, T × ιZ q)) R)
    (AX : Matrix IX IX R) (AZ : T → Matrix (Σ q, ιZ q) (Σ q, ιZ q) R) (hQ : Q = Blk(AX, AZ))
    (t : T) (i : Σ q, ιZ q) (j : J) :
    (A + Q * U) (.inr ⟨i.1, t, i.2⟩) j =
      A (.inr ⟨i.1, t, i.2⟩) j + ∑ i', AZ t i i' * U (.inr ⟨i'.1, t, i'.2⟩) j := by
  rw [Matrix.add_apply, hQ, bulkBlock_mul_inr]

/-- A weighted sum of transformed block diagonal matrices is block diagonal, with the same weighted
sums of the transformed blocks. -/
@[blueprint "HodgeAtoms.bulkBlock_sum_diagonal_mul_map"]
theorem bulkBlock_sum_diagonal_mul_map {R IX T A : Type} {ιZ : ℕ → Type} [NonAssocSemiring R]
    [DecidableEq T] [Fintype A] [Fintype (IX ⊕ (Σ q, T × ιZ q))]
    [DecidableEq (IX ⊕ (Σ q, T × ιZ q))] (σ : R →+* R)
    (w : A → (IX ⊕ (Σ q, T × ιZ q)) → R) (wX : A → IX → R) (wZ : A → (Σ q, ιZ q) → R)
    (hwX : ∀ b i, w b (.inl i) = wX b i) (hwZ : ∀ b i, w b (.inr i) = wZ b ⟨i.1, i.2.2⟩)
    (AX : A → Matrix IX IX R) (AZ : A → T → Matrix (Σ q, ιZ q) (Σ q, ιZ q) R) :
    ∑ b, Matrix.diagonal (w b) *
        (Blk(AX b, AZ b) : Matrix (IX ⊕ (Σ q, T × ιZ q)) (IX ⊕ (Σ q, T × ιZ q)) R).map σ =
      (Blk((Matrix.of fun i i' => ∑ b, wX b i * σ (AX b i i')),
          (fun t => Matrix.of fun i i' => ∑ b, wZ b i * σ (AZ b t i i'))) :
        Matrix (IX ⊕ (Σ q, T × ιZ q)) (IX ⊕ (Σ q, T × ιZ q)) R) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_mul, Matrix.map_apply]
  rcases i with i | ⟨q, t, i⟩ <;> rcases j with j | ⟨q', t', j⟩
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, hwX]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
  · by_cases ht : t = t'
    · subst ht
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, Matrix.blockDiagonal_apply_eq,
        Matrix.of_apply, hwZ]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply,
        Matrix.blockDiagonal_apply_ne _ _ _ ht, map_zero, mul_zero, Finset.sum_const_zero]

end HodgeAtoms
