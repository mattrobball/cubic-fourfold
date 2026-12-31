module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Field

public section

namespace HodgeAtoms

/-- Parity-preserving linear combinations of supercommuting elements of a
complex algebra supercommute. Each odd combination has square zero. -/
theorem reconstructed_linear_supercommute
    {T : Type} [Ring T] [Algebra ℂ T] {K J : Type} [Fintype J]
    (p : K → ZMod 2) (q : J → ZMod 2) (x : J → T)
    (hx : ∀ i j, x i * x j = (if q i = 1 ∧ q j = 1 then (-1 : ℂ) else 1) • (x j * x i))
    (U : Matrix K J ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = q j) :
    let Y := fun i => ∑ j, U i j • x j
    (∀ i j, Y i * Y j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℂ) else 1) • (Y j * Y i)) ∧
      ∀ i, p i = 1 → Y i * Y i = 0 := by
  intro Y
  have hy (i j : K) : Y i * Y j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℂ) else 1) • (Y j * Y i) := by
    change (∑ a, U i a • x a) * (∑ b, U j b • x b) =
      _ • ((∑ b, U j b • x b) * (∑ a, U i a • x a))
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : U i a = 0
    · simp [ha]
    by_cases hb : U j b = 0
    · simp [hb]
    rw [hU i a ha, hU j b hb, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, hx a b, ← mul_smul (U i a) (U j b),
      ← mul_smul (U j b) (U i a), mul_comm (U i a)]
    exact smul_comm _ _ _
  refine ⟨hy, ?_⟩
  intro i hi
  have hn : Y i * Y i = -(Y i * Y i) := by simpa [hi] using hy i i
  have hz : (2 : ℂ) • (Y i * Y i) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hn
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

end HodgeAtoms
