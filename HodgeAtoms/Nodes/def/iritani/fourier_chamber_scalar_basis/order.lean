module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- The number of chamber elements of strictly smaller energy than `l`. -/
noncomputable def fourierChamberScalarBasisRank {L : Type*} [AddCommGroup L] (C : AddSubmonoid L)
    (e : L →+ ℝ) (l : L) : ℕ :=
  {l' | l' ∈ C ∧ e l' < e l}.ncard

/-- A natural measure on chamber pairs `(l, m)`: twice raised to the energy rank,
times one plus the total bulk exponent. -/
noncomputable def fourierChamberScalarBasisMeasure {L J : Type*} [AddCommGroup L] (C : AddSubmonoid L)
    (e : L →+ ℝ) (x : L × (J →₀ ℕ)) : ℕ :=
  2 ^ (fourierChamberScalarBasisRank C e x.1) * (x.2.sum (fun _ a => a) + 1)

open scoped Classical in
/-- The finitely many splits of a chamber pair `(l, m)` into two chamber parts,
recorded by the first lattice part and a pair of bulk exponents summing to `m`. -/
noncomputable def fourierChamberScalarBasisParts {L J : Type*} [AddCommGroup L] (C : AddSubmonoid L)
    (e : L →+ ℝ) (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite) (l : L) (m : J →₀ ℕ) :
    Finset (L × ((J →₀ ℕ) × (J →₀ ℕ))) := by
  letI : DecidableEq J := Classical.decEq J
  exact ((hfin (e l + 1)).toFinset.filter (fun l1 => l1 ∈ C ∧ l - l1 ∈ C)) ×ˢ
    Finset.antidiagonal m

/-- Membership in the finset of splits of `(l, m)`: the first lattice part lies in
the chamber, its complement in the chamber, and the bulk parts sum to `m`. -/
theorem fourierChamberScalarBasisParts_mem {L J : Type*} [AddCommGroup L]
    {C : AddSubmonoid L} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite) {l : L} {m : J →₀ ℕ}
    {p : L × ((J →₀ ℕ) × (J →₀ ℕ))} :
    p ∈ fourierChamberScalarBasisParts C e hfin l m ↔
      p.1 ∈ C ∧ l - p.1 ∈ C ∧ p.2.1 + p.2.2 = m := by
  have he_nonneg : ∀ x : L, x ∈ C → 0 ≤ e x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · exact (he x hx hx0).le
  simp only [fourierChamberScalarBasisParts, Finset.mem_product, Finset.mem_filter,
    Set.Finite.mem_toFinset, Finset.mem_antidiagonal, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨-, h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨h1, ?_⟩, h1, h2⟩, h3⟩
    have hsum : e p.1 + e (l - p.1) = e l := by
      rw [← map_add]
      congr 1
      abel
    have hle : e p.1 ≤ e l := by linarith [he_nonneg _ h2]
    linarith

/-- A proper chamber part of `(l, m)` has strictly smaller measure than `(l, m)`. -/
theorem fourierChamberScalarBasisMeasure_lt {L J : Type*} [AddCommGroup L]
    {C : AddSubmonoid L} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {l1 l2 l : L} {m1 m2 m : J →₀ ℕ}
    (hl1 : l1 ∈ C) (hl2 : l2 ∈ C) (hl : l1 + l2 = l) (hm : m1 + m2 = m)
    (hne : (l1, m1) ≠ (l, m)) :
    fourierChamberScalarBasisMeasure C e (l1, m1) <
      fourierChamberScalarBasisMeasure C e (l, m) := by
  have he_nonneg : ∀ x : L, x ∈ C → 0 ≤ e x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · exact (he x hx hx0).le
  have hsum_eq : m.sum (fun _ a => a) =
      m1.sum (fun _ a => a) + m2.sum (fun _ a => a) := by
    rw [← hm]
    refine Finsupp.sum_add_index' (fun j => by simp) (fun j a b => by simp)
  have hsle : m1.sum (fun _ a => a) ≤ m.sum (fun _ a => a) := by
    rw [hsum_eq]; exact Nat.le_add_right _ _
  have he_le : e l1 ≤ e l := by
    have hsum : e l1 + e l2 = e l := by rw [← map_add, hl]
    linarith [he_nonneg _ hl2]
  unfold fourierChamberScalarBasisMeasure
  dsimp only
  by_cases hlt : e l1 < e l
  · have hr : fourierChamberScalarBasisRank C e l1 <
        fourierChamberScalarBasisRank C e l := by
      unfold fourierChamberScalarBasisRank
      refine Set.ncard_lt_ncard ?_ (hfin (e l))
      constructor
      · rintro x ⟨hx1, hx2⟩
        exact ⟨hx1, hx2.trans hlt⟩
      · intro hsup
        have hmem : l1 ∈ {x | x ∈ C ∧ e x < e l} := ⟨hl1, hlt⟩
        have hcontra := hsup hmem
        exact (lt_irrefl _ hcontra.2).elim
    calc 2 ^ fourierChamberScalarBasisRank C e l1 * (m1.sum (fun _ a => a) + 1)
        ≤ 2 ^ fourierChamberScalarBasisRank C e l1 * (m.sum (fun _ a => a) + 1) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hsle 1)
      _ < 2 ^ fourierChamberScalarBasisRank C e l * (m.sum (fun _ a => a) + 1) :=
          Nat.mul_lt_mul_of_pos_right
            (pow_lt_pow_right₀ (by norm_num) hr) (Nat.succ_pos _)
  · have heeq : e l1 = e l := le_antisymm he_le (not_lt.mp hlt)
    have hl2eq : l2 = 0 := by
      by_contra hne2
      have hpos := he l2 hl2 hne2
      have hsum : e l1 + e l2 = e l := by rw [← map_add, hl]
      linarith
    have hl1eq : l1 = l := by rw [← hl, hl2eq, add_zero]
    have hm2ne : m2 ≠ 0 := by
      intro hm20
      apply hne
      rw [hm20, add_zero] at hm
      exact Prod.ext hl1eq hm
    have hslt : m1.sum (fun _ a => a) < m.sum (fun _ a => a) := by
      rw [hsum_eq]
      have hpos : 0 < m2.sum (fun _ a => a) := by
        obtain ⟨j, hj⟩ : ∃ j, m2 j ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hm2ne (Finsupp.ext hcon)
        have hle := Finset.single_le_sum (fun i _ => Nat.zero_le (m2 i))
          (Finsupp.mem_support_iff.2 hj)
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj) hle
      omega
    have hreq : fourierChamberScalarBasisRank C e l1 =
        fourierChamberScalarBasisRank C e l := by rw [hl1eq]
    rw [hreq]
    exact (Nat.mul_lt_mul_left (pow_pos (by norm_num) _)).mpr
      (Nat.add_lt_add_right hslt 1)

end HodgeAtoms
