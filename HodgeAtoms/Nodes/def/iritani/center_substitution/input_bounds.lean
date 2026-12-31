module

public import HodgeAtoms.Nodes.«def».iritani.center_descendant_input_coefficient
public import Mathlib.Order.Lex
import Mathlib.Basic.Finite.Prod

public section

open scoped Classical

namespace HodgeAtoms

variable {F D M J : Type} [TopologicalSpace F] [Zero D] [Zero M]
    (φ : Module.Basis J ℂ (OrdinaryCohomologyRing F ℂ))
    (e : D → M → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))

/-- The inverse-lambda order gives a uniform upper bound for the active lambda
powers, including the possible subtraction of the unit at power zero. -/
theorem centerDescendantInputCoefficient_bounded (d : D) (m : M) :
    ∃ c : ℕ, ∀ b : J ×ₗ (ℕ ×ₗ ℤ),
      centerDescendantInputCoefficient φ e (ofLex b).1 (ofLex (ofLex b).2).1
        (ofLex (ofLex b).2).2 d m ≠ 0 → (ofLex (ofLex b).2).2 ≤ (c : ℤ) := by
  refine ⟨(-(e d m).order).toNat, fun b hb => ?_⟩
  let k := (ofLex (ofLex b).2).2
  by_cases hk : k = 0
  · change k ≤ _
    omega
  have he : (e d m).coeff (-k) ≠ 0 := by
    intro h
    apply hb
    rw [centerDescendantInputCoefficient_apply, h, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, ite_eq_right (fun h' => hk h'.2.2.2), sub_zero, map_zero,
      Finsupp.zero_apply]
  have := HahnSeries.order_le_of_coeff_ne_zero he
  change k ≤ _
  omega

/-- At each fixed lambda power the Laurent polynomial in z and the finite
basis allow only finitely many active descendant labels. -/
theorem centerDescendantInputCoefficient_finite [Finite J] (d : D) (m : M) (k : ℤ) :
    {b : J ×ₗ (ℕ ×ₗ ℤ) | (ofLex (ofLex b).2).2 = k ∧
      centerDescendantInputCoefficient φ e (ofLex b).1 (ofLex (ofLex b).2).1
        (ofLex (ofLex b).2).2 d m ≠ 0}.Finite := by
  let U := insert (0 : ℤ) ((e d m).coeff (-k)).coeff.support
  let f : J × ℤ → J ×ₗ (ℕ ×ₗ ℤ) := fun p => toLex (p.1, toLex ((p.2 + 1).toNat, k))
  refine ((Set.finite_univ (α := J) |>.prod U.finite_toSet).image f).subset ?_
  rintro b ⟨hb, hne⟩
  let n := (ofLex (ofLex b).2).1
  refine ⟨((ofLex b).1, (n : ℤ) - 1), ⟨Set.mem_univ _, ?_⟩, ?_⟩
  · change (n : ℤ) - 1 ∈ U
    by_cases h : n = 1
    · rw [h, Nat.cast_one, sub_self]
      exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr ?_)
    intro he
    apply hne
    rw [centerDescendantInputCoefficient_apply, hb, he, ite_eq_right (fun he' => h he'.2.2.1),
      sub_zero, map_zero, Finsupp.zero_apply]
  · change toLex ((ofLex b).1, toLex ((((n : ℤ) - 1) + 1).toNat, k)) = b
    rw [sub_add_cancel, Int.toNat_natCast, ← hb]
    rfl

end HodgeAtoms
