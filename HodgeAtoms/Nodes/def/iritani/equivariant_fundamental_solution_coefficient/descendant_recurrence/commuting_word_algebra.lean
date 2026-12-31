module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

open scoped BigOperators

namespace HodgeAtoms

universe u

/-- Expanding a finite word of commuting homogeneous linear operators `m • ψ - a • Λ` (`m > 0`)
on any `ℤ`-graded `ℚ`-vector space produces a homogeneous linear combination of `Λ^{D - j} ψ^j`
with nonzero leading coefficient `c D`. -/
theorem exists_commuting_word_expansion (w : List ({m : ℕ // 0 < m} × ℤ)) :
    ∃ c : ℕ → ℚ, c w.length ≠ 0 ∧ (∀ j, w.length < j → c j = 0) ∧
      ∀ {M : ℤ → Type u} [∀ d, AddCommGroup (M d)] [∀ d, Module ℚ (M d)]
        (ψ Λ : ∀ d : ℤ, M d →ₗ[ℚ] M (d - 1))
        (_hcomm : ∀ (d : ℤ) (x : M d), ψ (d - 1) (Λ d x) = Λ (d - 1) (ψ d x))
        (d : ℤ) (x : M d),
        let stepψ : (Σ t, M t) → (Σ t, M t) := fun p => ⟨p.1 - 1, ψ p.1 p.2⟩
        let stepΛ : (Σ t, M t) → (Σ t, M t) := fun p => ⟨p.1 - 1, Λ p.1 p.2⟩
        let stepOp : ({m : ℕ // 0 < m} × ℤ) → (Σ t, M t) → (Σ t, M t) :=
          fun r p => ⟨p.1 - 1, (r.1.1 : ℚ) • ψ p.1 p.2 - (r.2 : ℚ) • Λ p.1 p.2⟩
        (w.foldr stepOp ⟨d, x⟩).2 = 0 →
          ∑ j ∈ Finset.range (w.length + 1),
            c j • (DirectSum.of M (stepΛ^[w.length - j] (stepψ^[j] ⟨d, x⟩)).1
              (stepΛ^[w.length - j] (stepψ^[j] ⟨d, x⟩)).2) = 0 := by
  classical
  have hpoly : ∀ (v : List ({m : ℕ // 0 < m} × ℤ)),
      ∃ c : ℕ → ℚ, c v.length ≠ 0 ∧ (∀ j, v.length < j → c j = 0) ∧
        ∀ {A : Type u} [AddCommGroup A] [Module ℚ A] (P Q : Module.End ℚ A),
          Commute P Q →
          (v.map (fun r => (r.1.1 : ℚ) • P - (r.2 : ℚ) • Q)).prod =
            ∑ j ∈ Finset.range (v.length + 1), c j • (Q ^ (v.length - j) * P ^ j) := by
    intro v
    induction v with
    | nil =>
      refine ⟨fun j => if j = 0 then 1 else 0, by simp, fun j hj => by
        simp only [List.length_nil] at hj
        exact ite_eq_right (Nat.ne_of_gt hj), ?_⟩
      intro A _ _ P Q _
      simp
    | cons r rest ih =>
      obtain ⟨c, hcTop, hcGt, hcEq⟩ := ih
      let c' : ℕ → ℚ := fun j =>
        (if j = 0 then 0 else (r.1.1 : ℚ) * c (j - 1)) - (r.2 : ℚ) * c j
      refine ⟨c', ?_, ?_, ?_⟩
      · dsimp only [c', List.length_cons]
        rw [ite_eq_right (Nat.succ_ne_zero _), hcGt (rest.length + 1) (Nat.lt_succ_self _),
          mul_zero, sub_zero, Nat.add_sub_cancel]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.1.2)) hcTop
      · intro j hj
        dsimp only [c', List.length_cons] at hj ⊢
        rw [hcGt j (by omega), mul_zero, sub_zero]
        split_ifs with h0
        · rfl
        · rw [hcGt (j - 1) (by omega), mul_zero]
      · intro A _ _ P Q hPQ
        rw [List.map_cons, List.prod_cons, hcEq P Q hPQ, List.length_cons]
        have hPmul : ∀ j, P * (Q ^ (rest.length - j) * P ^ j) =
            Q ^ (rest.length - j) * P ^ (j + 1) := by
          intro j
          rw [← mul_assoc, (hPQ.pow_right (rest.length - j)).eq, mul_assoc, ← pow_succ']
        have hQmul : ∀ j, j ≤ rest.length → Q * (Q ^ (rest.length - j) * P ^ j) =
            Q ^ (rest.length + 1 - j) * P ^ j := by
          intro j hj
          rw [← mul_assoc, ← pow_succ', show rest.length - j + 1 = rest.length + 1 - j by omega]
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, Finset.mul_sum, Finset.mul_sum,
          Finset.smul_sum, Finset.smul_sum]
        have h1 : ∑ j ∈ Finset.range (rest.length + 1),
            (r.1.1 : ℚ) • (P * (c j • (Q ^ (rest.length - j) * P ^ j))) =
            ∑ j ∈ Finset.range (rest.length + 1),
              ((r.1.1 : ℚ) * c j) • (Q ^ (rest.length - j) * P ^ (j + 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_smul_comm, smul_smul, hPmul j]
        have h2 : ∑ j ∈ Finset.range (rest.length + 1),
            (r.2 : ℚ) • (Q * (c j • (Q ^ (rest.length - j) * P ^ j))) =
            ∑ j ∈ Finset.range (rest.length + 1),
              ((r.2 : ℚ) * c j) • (Q ^ (rest.length + 1 - j) * P ^ j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [mul_smul_comm, smul_smul, hQmul j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [h1, h2]
        have hR : ∑ j ∈ Finset.range (rest.length + 2),
            c' j • (Q ^ (rest.length + 1 - j) * P ^ j) =
            (∑ j ∈ Finset.range (rest.length + 2),
              (if j = 0 then (0 : ℚ) else (r.1.1 : ℚ) * c (j - 1)) •
                (Q ^ (rest.length + 1 - j) * P ^ j)) -
            (∑ j ∈ Finset.range (rest.length + 2),
              ((r.2 : ℚ) * c j) • (Q ^ (rest.length + 1 - j) * P ^ j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [c']
          rw [sub_smul]
        rw [hR]
        congr 1
        · symm
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, zero_smul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show rest.length + 1 - (j + 1) = rest.length - j by omega]
        · symm
          rw [Finset.sum_range_succ, hcGt (rest.length + 1) (Nat.lt_succ_self _), mul_zero,
            zero_smul, add_zero]
  obtain ⟨c, hcTop, hcGt, hcEq⟩ := hpoly w
  refine ⟨c, hcTop, hcGt, ?_⟩
  intro M _ _ ψ Λ hcomm d x stepψ stepΛ stepOp hzero
  let P : Module.End ℚ (DirectSum ℤ M) :=
    DirectSum.toModule ℚ ℤ (DirectSum ℤ M) fun t => (DirectSum.lof ℚ ℤ M (t - 1)).comp (ψ t)
  let Q : Module.End ℚ (DirectSum ℤ M) :=
    DirectSum.toModule ℚ ℤ (DirectSum ℤ M) fun t => (DirectSum.lof ℚ ℤ M (t - 1)).comp (Λ t)
  have hP_of (t : ℤ) (y : M t) : P (DirectSum.of M t y) = DirectSum.of M (t - 1) (ψ t y) := by
    change DirectSum.toModule ℚ ℤ (DirectSum ℤ M) _ (DirectSum.lof ℚ ℤ M t y) = _
    rw [DirectSum.toModule_lof]
    rfl
  have hQ_of (t : ℤ) (y : M t) : Q (DirectSum.of M t y) = DirectSum.of M (t - 1) (Λ t y) := by
    change DirectSum.toModule ℚ ℤ (DirectSum ℤ M) _ (DirectSum.lof ℚ ℤ M t y) = _
    rw [DirectSum.toModule_lof]
    rfl
  have hPQ : Commute P Q := by
    apply LinearMap.ext
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | of t y =>
      change P (Q (DirectSum.of M t y)) = Q (P (DirectSum.of M t y))
      rw [hQ_of, hP_of, hP_of, hQ_of, hcomm]
  have hstepψ : ∀ (k : ℕ) (p : Σ t, M t),
      (P ^ k) (DirectSum.of M p.1 p.2) =
        DirectSum.of M (stepψ^[k] p).1 (stepψ^[k] p).2 := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      exact hP_of _ _
  have hstepΛ : ∀ (k : ℕ) (p : Σ t, M t),
      (Q ^ k) (DirectSum.of M p.1 p.2) =
        DirectSum.of M (stepΛ^[k] p).1 (stepΛ^[k] p).2 := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih =>
      intro p
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      exact hQ_of _ _
  have hfold : ∀ (v : List ({m : ℕ // 0 < m} × ℤ)) (p : Σ t, M t),
      (v.map (fun r => (r.1.1 : ℚ) • P - (r.2 : ℚ) • Q)).prod (DirectSum.of M p.1 p.2) =
        DirectSum.of M (v.foldr stepOp p).1 (v.foldr stepOp p).2 := by
    intro v
    induction v with
    | nil => intro p; rfl
    | cons r rest ih =>
      intro p
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, List.foldr_cons]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, hP_of, hQ_of, stepOp]
      change (r.1.1 : ℚ) • DirectSum.lof ℚ ℤ M _ _ - (r.2 : ℚ) • DirectSum.lof ℚ ℤ M _ _ =
        DirectSum.lof ℚ ℤ M _ _
      exact ((map_smul (DirectSum.lof ℚ ℤ M _) _ _).symm.trans rfl) ▸
        (by rw [← map_smul, ← map_smul, ← map_sub])
  have hev := congrArg (fun f : Module.End ℚ (DirectSum ℤ M) => f (DirectSum.of M d x))
    (hcEq P Q hPQ)
  rw [hfold w ⟨d, x⟩, hzero, map_zero, LinearMap.sum_apply] at hev
  refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hev.symm
  rw [LinearMap.smul_apply, mul_apply_eq_comp, hstepψ j ⟨d, x⟩, hstepΛ]

end HodgeAtoms
