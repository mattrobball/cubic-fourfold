module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.Ring

public section
open IsLocalRing
namespace HodgeAtoms

/-- Triviality on residue and cotangent spaces implies triviality on
the entire associated graded ring. -/
theorem bigJFixed_tangent_power {R : Type*} [CommRing R] (I : Ideal R) (f : R →+* R)
    (res : ∀ x, f x - x ∈ I) (cot : ∀ x ∈ I, f x - x ∈ I ^ 2)
    (n : ℕ) (x : R) (hx : x ∈ I ^ n) : f x - x ∈ I ^ (n+1) := by
  induction n generalizing x with
  | zero => simpa using res x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      have fz : f z ∈ I := by simpa using I.add_mem (res z) hz
      rw [map_mul,show f y * f z - y * z = (f y - y) * f z + y * (f z - z) by ring]
      apply add_mem
      · rw [pow_succ I (n+1)]
        exact Ideal.mul_mem_mul (ih y hy) fz
      · rw [show n+1+1 = n+2 by rfl,pow_add]
        exact Ideal.mul_mem_mul hy (cot z hz)
    · intro y z hy hz
      rw [map_add,add_sub_add_comm]
      exact add_mem hy hz

/-- A periodic point that is fixed to one order is fixed to the next
when the period is invertible and the graded action is trivial. -/
theorem bigJFixed_torsion_step {R : Type*} [CommRing R] (I : Ideal R) (f : R →+* R)
    (n : ℕ) (graded : ∀ y ∈ I ^ n, f y - y ∈ I ^ (n+1))
    (x : R) (hx : f x - x ∈ I ^ n) (N : ℕ) (unit : IsUnit (N : R))
    (period : f^[N] x = x) : f x - x ∈ I ^ (n+1) := by
  let d := f x - x
  have aux (k : ℕ) : f^[k] x - x - k * d ∈ I ^ (n+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : f^[k] x - x ∈ I ^ n := by
        have a := Ideal.pow_le_pow_right (I := I) (Nat.le_succ n) ih
        simpa [d] using add_mem a ((I ^ n).mul_mem_left (k : R) hx)
      have b := graded _ h
      rw [map_sub] at b
      rw [Function.iterate_succ_apply',Nat.cast_succ]
      convert add_mem b ih using 1
      unfold d
      ring
  have h : (N : R) * d ∈ I ^ (n+1) := by simpa [period] using aux N
  simpa [← mul_assoc] using (I ^ (n+1)).mul_mem_left (↑unit.unit⁻¹ : R) h

/-- A finite-order automorphism of a Noetherian local branch fixing
the residue field and cotangent space is the identity if its order is a unit. -/
theorem bigJFixed_torsion_germ {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (f : R →+* R) (res : ∀ x, f x - x ∈ maximalIdeal R)
    (cot : ∀ x ∈ maximalIdeal R, f x - x ∈ maximalIdeal R ^ 2)
    (N : ℕ) (unit : IsUnit (N : R)) (period : ∀ x, f^[N] x = x) :
    f = RingHom.id R := by
  ext x
  change f x = x
  apply sub_eq_zero.mp
  change f x - x ∈ (⊥ : Ideal R)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top,
    Submodule.mem_iInf]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    exact bigJFixed_torsion_step _ f n (bigJFixed_tangent_power _ f res cot n) x ih N unit (period x)

end HodgeAtoms
