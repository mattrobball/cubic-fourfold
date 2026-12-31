module

public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.Torsion.Field

public section

namespace HodgeAtoms
open TauCeti SuperMvPowerSeries

/-- Pair each variable with its image under a parity-preserving linear
change. The pairs supercommute, and the new odd variables square to zero. -/
theorem supercommute_linear_variable_pairs
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (U : Matrix K K ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j) :
    let Y := fun i => ∑ j, U i j • X p (AlgHom.id ℂ ℂ) j
    let V := fun i => (X p (AlgHom.id ℂ ℂ) i, Y i)
    (∀ i j, V i * V j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • (V j * V i)) ∧
      ∀ i, p i = 1 → Y i * Y i = 0 := by
  classical
  intro Y V
  let x := X p (AlgHom.id ℂ ℂ)
  have hx (i j : K) : x i * x j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • (x j * x i) := by
    rw [X_mul_X]
    congr 1
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 (p i) with hi | hi <;> rcases h01 (p j) with hj | hj <;> simp [hi, hj]
  have hy (i j : K) : Y i * Y j =
      (if p i = 1 ∧ p j = 1 then (-1 : ℤˣ) else 1) • (Y j * Y i) := by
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
      mul_smul_comm, hx a b, smul_smul (U i a), smul_smul (U j b), mul_comm (U i a)]
    split <;> simp
  constructor
  · exact fun i j => Prod.ext (hx i j) (hy i j)
  · intro i hi
    have hn : Y i * Y i = -(Y i * Y i) := by simpa [hi] using hy i i
    have hz : (2 : ℂ) • (Y i * Y i) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hn
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

end HodgeAtoms
