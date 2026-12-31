module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Tuple.Basic

public section

open scoped Classical

namespace HodgeAtoms

/-- Deleting an even-degree entry from a tuple leaves its Koszul sign unchanged. -/
theorem bulkKoszulSign_delete_even {J : Type*} [LinearOrder J] (w : J → ℤ) {m : ℕ}
    (ℓ : Fin (m + 1) → J) (a : Fin (m + 1)) (ha : Even (w (ℓ a))) :
    bulkKoszulSign w ℓ =
      bulkKoszulSign w (fun i : Fin m => ℓ (a.succAbove i)) := by
  classical
  rw [bulkKoszulSign_pow_eq, bulkKoszulSign_pow_eq]
  congr 1
  let f : Fin (m + 1) → Fin (m + 1) → ℕ := fun x y =>
    if x < y ∧ Odd (w (ℓ x)) ∧ Odd (w (ℓ y)) ∧ ℓ y < ℓ x then 1 else 0
  let g : Fin m → Fin m → ℕ := fun x y =>
    if x < y ∧ Odd (w (ℓ (a.succAbove x))) ∧ Odd (w (ℓ (a.succAbove y))) ∧
      ℓ (a.succAbove y) < ℓ (a.succAbove x) then 1 else 0
  have hxa : ∀ y : Fin (m + 1), f a y = 0 := by
    intro y
    simp [f, Int.not_odd_iff_even.mpr ha]
  have hay : ∀ x : Fin (m + 1), f x a = 0 := by
    intro x
    simp [f, Int.not_odd_iff_even.mpr ha]
  have hinner : ∀ x : Fin m,
      (∑ y : Fin (m + 1), f (a.succAbove x) y) =
        ∑ y : Fin m, f (a.succAbove x) (a.succAbove y) := by
    intro x
    rw [Fin.sum_univ_succAbove (fun y => f (a.succAbove x) y) a]
    rw [show f (a.succAbove x) a = 0 from hay _]
    rw [zero_add]
  have hsplit :
      (∑ x : Fin (m + 1), ∑ y : Fin (m + 1), f x y) =
        ∑ x : Fin m, ∑ y : Fin m, f (a.succAbove x) (a.succAbove y) := by
    rw [Fin.sum_univ_succAbove (fun x => ∑ y : Fin (m + 1), f x y) a]
    have hfirst : (∑ y : Fin (m + 1), f a y) = 0 := by
      refine Finset.sum_eq_zero fun y _ => hxa y
    rw [hfirst, zero_add]
    exact Finset.sum_congr rfl fun x _ => hinner x
  rw [hsplit]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [f, g]
  by_cases h : x < y
  · have hiff : (a.succAbove x < a.succAbove y) ↔ x < y :=
      Fin.succAbove_lt_succAbove_iff
    simp [h, hiff]
  · have hiff : ¬ (a.succAbove x < a.succAbove y) := by
      rwa [Fin.succAbove_lt_succAbove_iff]
    simp [h, hiff]

/-- Deleting an even-degree entry from a tuple leaves the profile sign unchanged. -/
theorem eps_delete_even {J : Type*} [Fintype J] [LinearOrder J]
    (deg : J → ℕ) (i j k : J) {m : ℕ} (ℓ : Fin (m + 1) → J)
    (a : Fin (m + 1)) (ha : Even (deg (ℓ a))) :
    (-1 : ℤˣ) ^ (∑ x : Fin (m + 1), deg (ℓ x) * (deg i + deg j + deg k +
        ∑ b ∈ Finset.univ.filter (· < x), deg (ℓ b))) =
      (-1 : ℤˣ) ^ (∑ x : Fin m, deg (ℓ (a.succAbove x)) * (deg i + deg j + deg k +
        ∑ b ∈ Finset.univ.filter (· < x), deg (ℓ (a.succAbove b)))) := by
  classical
  -- Key identity: twice the profile exponent is determined by the sum, square sum,
  -- and the total degree.
  have hExpKey : ∀ {m : ℕ} (g : Fin m → ℤ),
      2 * (∑ x : Fin m, g x * ((deg i : ℤ) + deg j + deg k +
          ∑ b ∈ Finset.univ.filter (· < x), g b)) =
        2 * (∑ x, g x) * ((deg i : ℤ) + deg j + deg k) +
          (∑ x, g x) ^ 2 - ∑ x, (g x) ^ 2 := by
    intro m g
    have hpart : ∀ x : Fin m,
        (∑ b ∈ Finset.univ.filter (· < x), g x * g b) +
          (∑ b ∈ Finset.univ.filter (x < ·), g x * g b) + (g x) ^ 2 =
          ∑ b, g x * g b := by
      intro x
      have hsq : (g x) ^ 2 = ∑ b : Fin m, if b = x then g x * g b else 0 := by
        rw [Finset.sum_ite_eq']
        simp
        ring
      rw [hsq, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hbx : b < x
      · rw [if_pos hbx, if_neg (not_lt.mpr hbx.le), if_neg hbx.ne]
        ring
      · by_cases hxb : x < b
        · rw [if_neg (not_lt.mpr hxb.le), if_pos hxb, if_neg hxb.ne']
          ring
        · have hEq : b = x := le_antisymm (not_lt.mp hxb) (not_lt.mp hbx)
          subst hEq
          simp
    have htotal : (∑ x : Fin m, ∑ b : Fin m, g x * g b) = (∑ x, g x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    have hswap : (∑ x : Fin m, ∑ b ∈ Finset.univ.filter (x < ·), g x * g b) =
        ∑ x : Fin m, ∑ b ∈ Finset.univ.filter (· < x), g x * g b := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : y < x
      · rw [if_pos h, if_pos h, mul_comm]
      · rw [if_neg h, if_neg h]
    have h3 : (∑ x : Fin m, ((∑ b ∈ Finset.univ.filter (· < x), g x * g b) +
          (∑ b ∈ Finset.univ.filter (x < ·), g x * g b) + (g x) ^ 2)) =
        (∑ x, g x) ^ 2 := by
      rw [← htotal]
      exact Finset.sum_congr rfl fun x _ => hpart x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap] at h3
    have h4 : 2 * (∑ x : Fin m, g x * ((deg i : ℤ) + deg j + deg k +
          ∑ b ∈ Finset.univ.filter (· < x), g b)) =
        2 * (∑ x : Fin m, g x) * ((deg i : ℤ) + deg j + deg k) +
          2 * (∑ x : Fin m, ∑ b ∈ Finset.univ.filter (· < x), g x * g b) := by
      have hdist : ∀ x : Fin m, g x * ((deg i : ℤ) + deg j + deg k +
            ∑ b ∈ Finset.univ.filter (· < x), g b) =
          g x * ((deg i : ℤ) + deg j + deg k) +
            ∑ b ∈ Finset.univ.filter (· < x), g x * g b := by
        intro x
        rw [mul_add, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun x _ => hdist x), Finset.sum_add_distrib, mul_add,
        ← Finset.sum_mul]
      ring
    rw [h4]
    have hp2 : 2 * (∑ x : Fin m, ∑ b ∈ Finset.univ.filter (· < x), g x * g b) =
        (∑ x, g x) ^ 2 - ∑ x, (g x) ^ 2 := by linarith
    rw [hp2]
    ring
  let g1 : Fin (m + 1) → ℤ := fun x => (deg (ℓ x) : ℤ)
  let g2 : Fin m → ℤ := fun x => (deg (ℓ (a.succAbove x)) : ℤ)
  let B : ℤ := (deg i : ℤ) + deg j + deg k
  let E1 : ℕ := ∑ x : Fin (m + 1), deg (ℓ x) * (deg i + deg j + deg k +
    ∑ b ∈ Finset.univ.filter (· < x), deg (ℓ b))
  let E2 : ℕ := ∑ x : Fin m, deg (ℓ (a.succAbove x)) * (deg i + deg j + deg k +
    ∑ b ∈ Finset.univ.filter (· < x), deg (ℓ (a.succAbove b)))
  have hE1 : (E1 : ℤ) = ∑ x : Fin (m + 1), g1 x * (B +
      ∑ b ∈ Finset.univ.filter (· < x), g1 b) := by
    dsimp only [E1, g1, B]
    push_cast
    rfl
  have hE2 : (E2 : ℤ) = ∑ x : Fin m, g2 x * (B +
      ∑ b ∈ Finset.univ.filter (· < x), g2 b) := by
    dsimp only [E2, g2, B]
    push_cast
    rfl
  have hS1 : (∑ x : Fin (m + 1), g1 x) = g1 a + ∑ x : Fin m, g2 x := by
    rw [Fin.sum_univ_succAbove (fun x => g1 x) a]
  have hQ1 : (∑ x : Fin (m + 1), (g1 x) ^ 2) =
      (g1 a) ^ 2 + ∑ x : Fin m, (g2 x) ^ 2 := by
    rw [Fin.sum_univ_succAbove (fun x => (g1 x) ^ 2) a]
  have hK1 := hExpKey (g := g1)
  have hK2 := hExpKey (g := g2)
  have hB : ((deg i : ℤ) + deg j + deg k) = B := rfl
  rw [hB, hS1, hQ1] at hK1
  rw [hB] at hK2
  have hdiff2 : 2 * ((E1 : ℤ) - E2) =
      2 * g1 a * (B + ∑ x : Fin m, g2 x) := by
    rw [hE1, hE2]
    nlinarith [hK1, hK2]
  rcases ha with ⟨e, he⟩
  have hd : g1 a = 2 * (e : ℤ) := by
    dsimp only [g1]
    omega
  have hSnonneg : (0 : ℤ) ≤ B + ∑ x : Fin m, g2 x := by
    dsimp only [B, g2]
    have h1 : (0 : ℤ) ≤ (deg i : ℤ) := by positivity
    have h2 : (0 : ℤ) ≤ (deg j : ℤ) := by positivity
    have h3 : (0 : ℤ) ≤ (deg k : ℤ) := by positivity
    have h4 : (0 : ℤ) ≤ ∑ x : Fin m, (deg (ℓ (a.succAbove x)) : ℤ) := by
      exact Finset.sum_nonneg fun x _ => by positivity
    nlinarith
  rw [hd] at hdiff2
  have hdiff : (E1 : ℤ) - E2 = 2 * ((e : ℤ) * (B + ∑ x : Fin m, g2 x)) := by
    have hne : (2 : ℤ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hne
    calc 2 * ((E1 : ℤ) - E2) = 2 * (2 * (e : ℤ) * (B + ∑ x : Fin m, g2 x)) := by
          linarith
      _ = 2 * (2 * ((e : ℤ) * (B + ∑ x : Fin m, g2 x))) := by ring
  have hpar : E1 % 2 = E2 % 2 := by
    dsimp only [E1, E2] at hdiff ⊢
    omega
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hpow1 : (-1 : ℤ) ^ E1 = (-1 : ℤ) ^ (E1 % 2) := by
    conv_lhs => rw [show E1 = E1 % 2 + 2 * (E1 / 2) by omega]
    rw [pow_add, pow_mul]
    norm_num
  have hpow2 : (-1 : ℤ) ^ E2 = (-1 : ℤ) ^ (E2 % 2) := by
    conv_lhs => rw [show E2 = E2 % 2 + 2 * (E2 / 2) by omega]
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow1, hpow2, hpar]

end HodgeAtoms
