module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
namespace HodgeAtoms

/-- After matching the retained parameters, the Euler coefficients match in the
graph. Degree-two parameters have zero weight and discarded parameters map to zero. -/
theorem novikovGraph_eulerWeight {A S R I : Type*} [Ring A] [Algebra ℂ A] [Ring S]
    [Algebra ℂ S] [Ring R] [DecidableEq I] {s m : ℕ}
    (G : Subalgebra ℂ (A × S)) (ψ : R →+* S)
    (ret : Fin (s + 1) ↪ I) (d : I → ℕ) (hd0 : d (ret 0) = 0)
    (hd2 : ∀ j : Fin (s + 1), 1 ≤ j.val → j.val ≤ m → d (ret j) = 2)
    (k : {j : Fin (s + 1) // m < j.val} → ℕ)
    (hk : ∀ j, d (ret j.1) = 2 * k j)
    (u : I → A) (t : Fin (s + 1) → S)
    (hu : ∀ j, (u (ret j), t j) ∈ G)
    (hz : ∀ i, i ∉ Set.range ret → (u i, 0) ∈ G)
    (x : Option {j : Fin (s + 1) // m < j.val} → R)
    (hx : ∀ v, ψ (x v) = t (Option.elim' 0 Subtype.val v))
    (g : ℂ) (a : R) (ha : ψ a = algebraMap ℂ S g) (i : I) :
    (algebraMap ℂ A g + (1 - (d i : ℂ) / 2) • u i,
     ψ (a + (if i = ret 0 then x none else 0) +
        ∑ j : {j : Fin (s + 1) // m < j.val},
          if i = ret j.1 then ((1 : ℤ) - (k j : ℤ)) • x (some j) else 0)) ∈ G := by
  rw [add_assoc, map_add, ha]
  refine G.add_mem (G.algebraMap_mem g) (show ((1 - (d i : ℂ) / 2) • u i,
    ψ ((if i = ret 0 then x none else 0) + ∑ j : {j : Fin (s + 1) // m < j.val},
      if i = ret j.1 then ((1 : ℤ) - (k j : ℤ)) • x (some j) else 0)) ∈ G from ?_)
  by_cases hi : i ∈ Set.range ret
  · obtain ⟨j, rfl⟩ := hi
    by_cases hj : m < j.val
    · let b : {j : Fin (s + 1) // m < j.val} := ⟨j, hj⟩
      have hj0 : j ≠ 0 := by intro h; subst j; simp at hj
      rw [ite_eq_right (fun h => hj0 (ret.injective h)), zero_add, Finset.sum_eq_single b]
      · rw [ite_eq_left (show ret j = ret b.1 from rfl), map_zsmul, hx, hk b]
        let z : ℤ := 1 - (k b : ℤ)
        have hw : (1 - ((2 * k b : ℕ) : ℂ) / 2) = (z : ℂ) := by
          dsimp only [z]
          push_cast
          ring
        rw [hw, ← Int.cast_smul_eq_zsmul ℂ]
        exact G.smul_mem (hu j) (z : ℂ)
      · intro y _ hy
        exact ite_eq_right (fun h => hy (Subtype.ext (ret.injective h).symm))
      · simp
    · have hzero : ∀ y : {j : Fin (s + 1) // m < j.val}, ret j ≠ ret y.1 :=
        fun y h => hj ((ret.injective h).symm ▸ y.property)
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero, add_zero]
      by_cases hj0 : j = 0
      · subst j
        rw [ite_eq_left rfl, hx, hd0, Nat.cast_zero, zero_div, sub_zero, one_smul]
        exact hu 0
      · rw [ite_eq_right (fun h => hj0 (ret.injective h)), map_zero,
          hd2 j (Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))) (le_of_not_gt hj)]
        norm_num
        exact G.zero_mem
  · have hn : ∀ j, i ≠ ret j := fun j h => hi ⟨j, h.symm⟩
    simp only [hn, ↓reduceIte, Finset.sum_const_zero, add_zero, map_zero]
    simpa only [Prod.smul_mk, smul_zero] using G.smul_mem (hz i hi) (1 - (d i : ℂ) / 2)

end HodgeAtoms
