module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- If two vectors in `K^6` over a field are linearly independent, some 2 by 2
minor of the matrix with the two vectors as columns is nonzero. -/
@[blueprint "minor_pair_of_linearIndependent"]
theorem minor_pair_of_linearIndependent
    {K : Type*} [Field K] {w₁ w₂ : Fin 6 → K}
    (h : LinearIndependent K ![w₁, w₂]) :
    ∃ i j : Fin 6, i ≠ j ∧ w₁ i * w₂ j ≠ w₁ j * w₂ i := by
  classical
  have hw₁ : w₁ ≠ 0 := h.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw₁
  by_contra! hcon
  have hw₂ : w₂ = (w₂ i / w₁ i) • w₁ := by
    funext j
    rcases eq_or_ne j i with rfl | hji
    · rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
    · have hji' : i ≠ j := fun e => hji e.symm
      have hij := hcon i j hji'
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
      linear_combination hij
  exact (LinearIndependent.pair_iff' hw₁).mp h (w₂ i / w₁ i) hw₂.symm

end HodgeAtoms
