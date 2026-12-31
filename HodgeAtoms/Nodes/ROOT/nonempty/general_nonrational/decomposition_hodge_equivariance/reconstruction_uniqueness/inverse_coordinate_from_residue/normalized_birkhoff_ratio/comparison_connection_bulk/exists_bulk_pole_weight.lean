module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Extend an energy to all master monomials by charging one plus each lambda order. -/
@[blueprint "HodgeAtoms.exists_bulk_pole_weight"]
theorem exists_bulk_pole_weight {Λ I : Type} [AddCommGroup Λ] [Finite I]
    (C : AddSubmonoid Λ) (E : Λ →+ ℝ)
    (hpos : ∀ l ∈ C, l ≠ 0 → 0 < E l)
    (hfin : ∀ B : ℝ, {l : Λ | l ∈ C ∧ E l ≤ B}.Finite) :
    ∃ ρ : (Λ × ((I ×ₗ ℕ) →₀ ℕ)) →+ ℝ,
      (∀ l m, l ∈ C → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l,m)) ∧
      ∀ B : ℝ, {p : Λ × ((I ×ₗ ℕ) →₀ ℕ) | p.1 ∈ C ∧ ρ p ≤ B}.Finite := by
  classical
  let := Fintype.ofFinite I
  let w : ((I ×ₗ ℕ) →₀ ℕ) →+ ℕ := Finsupp.weight fun j : I ×ₗ ℕ => j.2 + 1
  have hterm (m : (I ×ₗ ℕ) →₀ ℕ) (j : I ×ₗ ℕ) (hj : j ∈ m.support) :
      m j * (j.2 + 1) ≤ w m := by
    simp only [w, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.single_le_sum (f := fun i => m i * (i.2 + 1)) (fun _ _ => Nat.zero_le _) hj
  have hnn (l : Λ) (hl : l ∈ C) : 0 ≤ E l := by
    by_cases h : l = 0
    · simp [h]
    exact (hpos l hl h).le
  let ρ : (Λ × ((I ×ₗ ℕ) →₀ ℕ)) →+ ℝ :=
    { toFun := fun p => E p.1 + (w p.2 : ℝ)
      map_zero' := by simp
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, map_add, Nat.cast_add]
        exact add_add_add_comm _ _ _ _ }
  refine ⟨ρ, ?_, ?_⟩
  · intro l m hl h
    change 0 < E l + (w m : ℝ)
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (hpos l hl h) (Nat.cast_nonneg _)
    obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr h
    have hm : 0 < w m := lt_of_lt_of_le
      (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (Nat.succ_pos _)) (hterm m j hj)
    exact add_pos_of_nonneg_of_pos (hnn l hl) (by exact_mod_cast hm)
  intro B
  obtain ⟨cut,hcut⟩ := exists_nat_gt B
  let T : Finset (I ×ₗ ℕ) := (Finset.univ ×ˢ Finset.range cut).map
    (toLex (α := I × ℕ)).toEmbedding
  let M : (I ×ₗ ℕ) →₀ ℕ := ∑ j ∈ T, Finsupp.single j cut
  refine ((hfin B).prod (Set.finite_Icc (0 : (I ×ₗ ℕ) →₀ ℕ) M)).subset ?_
  rintro ⟨l,m⟩ ⟨hl,hm⟩
  change E l + (w m : ℝ) ≤ B at hm
  have hlt : w m < cut := by
    have : (w m : ℝ) < cut := by linarith [hnn l hl]
    exact_mod_cast this
  refine ⟨⟨hl, by linarith [Nat.cast_nonneg (α := ℝ) (w m)]⟩, zero_le, ?_⟩
  change m ≤ M
  intro j
  by_cases hj : j ∈ m.support
  · have h := (hterm m j hj).trans_lt hlt
    have hj' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have ht : j ∈ T := by
      refine Finset.mem_map.mpr ⟨ofLex j, ?_, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
      exact (Nat.lt_succ_self j.2).trans ((Nat.le_mul_of_pos_left _ hj').trans_lt h)
    have hM : M j = cut := by simp [M, Finsupp.finsetSum_apply, Finsupp.single_apply, ht]
    rw [hM]
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h.le
  rw [Finsupp.notMem_support_iff.mp hj]
  exact Nat.zero_le _

end HodgeAtoms
