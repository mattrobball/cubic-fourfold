module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Ring.Parity

public section

open scoped Classical

namespace HodgeAtoms

/-- At the bulk monomial `1` a slice coefficient is the coefficient at the zero exponent. -/
theorem sliceCoefficient_origin {K : Type} [Fintype K] (db : {a : ℕ // 0 < a} → ℕ)
    (bulkIndex : K → {a : ℕ // 0 < a}) (stride : ℤ) (G : (K →₀ ℕ) → ℤ → ℂ) (m : ℕ) (k : ℤ) :
    let exponent
        (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
          Finset {k : {a : ℕ // 0 < a} // Odd (db k)})
        (k : {a : ℕ // 0 < a}) : ℕ :=
      if h : Even (db k) then mb.1 ⟨k, h⟩
      else if h' : Odd (db k) then if ⟨k, h'⟩ ∈ mb.2 then 1 else 0 else 0
    let mbInSlice mb := ∀ k, exponent mb k ≠ 0 → k ∈ Set.range bulkIndex
    let coordExponent mb : K →₀ ℕ :=
      Finsupp.onFinset Finset.univ (fun i => exponent mb (bulkIndex i)) (by simp)
    (if mbInSlice (0, ∅) ∧ m = 0 ∧ stride ∣ k then G (coordExponent (0, ∅)) (k / stride) else 0) =
      if m = 0 ∧ stride ∣ k then G 0 (k / stride) else 0 := by
  intro exponent mbInSlice coordExponent
  have hExp (k : {a : ℕ // 0 < a}) : exponent (0, ∅) k = 0 := by
    unfold exponent
    split
    · rfl
    · split <;> simp
  have hmb : mbInSlice (0, ∅) := fun k hk => (hk (hExp k)).elim
  have hexp : coordExponent (0, ∅) = 0 := by
    ext i
    exact hExp (bulkIndex i)
  rw [hexp]
  simp only [hmb, true_and]

end HodgeAtoms
