module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

public section

namespace HodgeAtoms

universe u

/-- A Laurent polynomial over a field of characteristic zero which vanishes at all units is
zero. -/
theorem coefficients_eq_zero_of_forall_zpow (K : Type u) [Field K] [CharZero K]
    (s : Finset ℤ) (c : ℤ → K) (h : ∀ t : Kˣ, ∑ d ∈ s, ((t ^ d : Kˣ) : K) * c d = 0) :
    ∀ d ∈ s, c d = 0 := by
  let ev : ℤ → (Kˣ →* K) := fun d => (Units.coeHom K).comp (zpowGroupHom d)
  have hev : Function.Injective ev := by
    intro m n hmn
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have h5 : ((2 : ℚ) ^ m : K) = ((2 : ℚ) ^ n : K) := by
      have h6 := DFunLike.congr_fun hmn (Units.mk0 2 h2)
      simpa [ev] using h6
    exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) (by exact_mod_cast h5)
  have hli : LinearIndependent K fun d => (ev d : Kˣ → K) :=
    (linearIndependent_monoidHom Kˣ K).comp ev hev
  refine linearIndependent_iff'.mp hli s c ?_
  funext t
  rw [Finset.sum_apply]
  refine (Finset.sum_congr rfl fun d _ => ?_).trans (h t)
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

end HodgeAtoms
