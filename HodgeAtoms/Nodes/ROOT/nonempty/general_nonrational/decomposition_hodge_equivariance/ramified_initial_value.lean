module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases

public section

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

/-- The initial value of the ramified coordinate vanishes off the root of unity and equals `b`
at the zero multiple. -/
theorem iritaniRamifiedInitialValue {A H : Type*} [AddCommGroup A] [Zero H]
    (F : (A × (Fin 3 → ℤ)) → H) (b : H)
    (hf : ∀ t : ℤ, F (t • qExponent A) = if t = 0 then b else 0) (s k : ℤ) :
    (if s ∣ k then F (0, ![0, 0 - k / s, k / s]) else 0) = if k = 0 then b else 0 := by
  have hq : qExponent A =
      (0, fun i : Fin 3 => if i.val = 1 then (1 : ℤ) else if i.val = 2 then -1 else 0) := rfl
  have hvec : (0, ![0, 0 - k / s, k / s]) = (-(k / s)) • qExponent A := by
    rw [hq]
    apply Prod.ext
    · show (0 : A) = (-(k / s)) • (0 : A)
      simp
    · funext i
      fin_cases i <;> simp [zsmul_eq_mul]
  by_cases hk : k = 0
  · subst k
    rw [ite_eq_left (dvd_zero s), hvec, hf]
    simp
  · by_cases h : s ∣ k
    · rw [ite_eq_left h, hvec, hf, ite_eq_right hk]
      have hne : k / s ≠ 0 := by
        intro hdiv
        apply hk
        have hm := Int.ediv_mul_cancel h
        rw [hdiv, Int.zero_mul] at hm
        exact hm.symm
      have hneg : ¬ (-(k / s) = 0) := by
        simpa using hne
      rw [ite_eq_right hneg]
    · rw [ite_eq_right h, ite_eq_right hk]
