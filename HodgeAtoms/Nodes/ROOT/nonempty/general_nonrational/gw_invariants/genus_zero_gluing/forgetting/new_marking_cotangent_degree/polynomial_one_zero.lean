module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open Polynomial

namespace HodgeAtoms.Stack

/-- Over `ℂ`, a nonzero polynomial whose only root is `a` is a nonzero constant times
`(X - a)^{\deg q}`. -/
@[blueprint "HodgeAtoms.Stack.exists_eq_C_mul_X_sub_C_pow"]
theorem exists_eq_C_mul_X_sub_C_pow (q : Polynomial ℂ) (a : ℂ) (hq : 0 < q.natDegree)
    (hz : ∀ z : ℂ, q.eval z = 0 → z = a) :
    ∃ c : ℂ, c ≠ 0 ∧ q = Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ q.natDegree := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hroots : q.roots = Multiset.replicate q.natDegree a := by
    rw [Multiset.eq_replicate]
    constructor
    · exact hsplit.natDegree_eq_card_roots.symm
    · intro b hb
      exact hz b ((Polynomial.mem_roots hq0).mp hb)
  refine ⟨q.leadingCoeff, (Polynomial.leadingCoeff_ne_zero).mpr hq0, ?_⟩
  calc
    q = Polynomial.C q.leadingCoeff * (q.roots.map (Polynomial.X - Polynomial.C ·)).prod :=
      hsplit.eq_prod_roots
    _ = Polynomial.C q.leadingCoeff *
          ((Multiset.replicate q.natDegree a).map (Polynomial.X - Polynomial.C ·)).prod := by
      rw [hroots]
    _ = Polynomial.C q.leadingCoeff * (Polynomial.X - Polynomial.C a) ^ q.natDegree := by
      rw [Multiset.map_replicate, Multiset.prod_replicate]

/-- If a nonzero polynomial over `ℂ` has `a` as its only root, its derivative does not vanish
away from `a`. -/
@[blueprint "HodgeAtoms.Stack.derivative_eval_ne_zero"]
theorem derivative_eval_ne_zero (q : Polynomial ℂ) (a z : ℂ) (hq : 0 < q.natDegree)
    (hz : ∀ z : ℂ, q.eval z = 0 → z = a) (hza : z ≠ a) : q.derivative.eval z ≠ 0 := by
  obtain ⟨c, hc, hqeq⟩ := exists_eq_C_mul_X_sub_C_pow q a hq hz
  have hm : (q.natDegree : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hq)
  have hzsub : z - a ≠ 0 := sub_ne_zero.mpr hza
  have h1 : q.derivative =
      Polynomial.derivative (Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ q.natDegree) :=
    congrArg Polynomial.derivative hqeq
  have h2 : (Polynomial.derivative
      (Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ q.natDegree)).eval z =
      c * ((q.natDegree : ℂ) * (z - a) ^ (q.natDegree - 1)) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_sub_C_pow]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  rw [h1, h2]
  exact mul_ne_zero hc (mul_ne_zero hm (pow_ne_zero _ hzsub))

end HodgeAtoms.Stack
