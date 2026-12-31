module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- A positive weight with finite sublevel sets on a cone extends to pairs of a cone element and a
bulk monomial, such that every nonempty set of pairs has an element of smallest weight. -/
theorem exists_coneMonomialOrder {Λ J : Type*} [AddCommGroup Λ] (cone : AddSubmonoid Λ)
    (φ : Λ →+ ℝ) (hφpos : ∀ l ∈ cone, l ≠ 0 → 0 < φ l)
    (hφfin : ∀ B : ℝ, {l | l ∈ cone ∧ φ l ≤ B}.Finite) :
    ∃ ρ : Λ × (J →₀ ℕ) →+ ℝ,
      (∀ l ∈ cone, ∀ m, (l, m) ≠ 0 → 0 < ρ (l, m)) ∧
      ∀ U : Set (Λ × (J →₀ ℕ)), U.Nonempty → (∀ s ∈ U, s.1 ∈ cone) →
        ∃ s₀ ∈ U, ∀ s ∈ U, ρ s₀ ≤ ρ s := by
  let ρ : Λ × (J →₀ ℕ) →+ ℝ := φ.comp (AddMonoidHom.fst Λ (J →₀ ℕ)) +
    ((Nat.castAddMonoidHom ℝ).comp Finsupp.degree).comp (AddMonoidHom.snd Λ (J →₀ ℕ))
  have hρ : ∀ l m, ρ (l, m) = φ l + ((Finsupp.degree m : ℕ) : ℝ) := fun _ _ => rfl
  refine ⟨ρ, fun l hl m h => ?_, fun U hU hUc => ?_⟩
  · rw [hρ]
    by_cases hl0 : l = 0
    · subst hl0
      have hm : m ≠ 0 := fun hm => h (by rw [hm]; rfl)
      have h1 : Finsupp.degree m ≠ 0 := fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h)
      rw [map_zero, zero_add]
      exact_mod_cast Nat.pos_of_ne_zero h1
    · exact add_pos_of_pos_of_nonneg (hφpos l hl hl0) (Nat.cast_nonneg _)
  · obtain ⟨u, hu⟩ := hU
    have hnn : ∀ l ∈ cone, 0 ≤ φ l := fun l hl => by
      by_cases hl0 : l = 0
      · rw [hl0, map_zero]
      · exact (hφpos l hl hl0).le
    have hfin : (ρ '' {s | s ∈ U ∧ ρ s ≤ ρ u}).Finite := by
      refine (((hφfin (ρ u)).image φ).image2 (fun x y : ℝ => x + y)
        ((Set.finite_Iic ⌈ρ u⌉₊).image (Nat.cast : ℕ → ℝ))).subset ?_
      rintro _ ⟨⟨l, m⟩, ⟨hs, hle⟩, rfl⟩
      have hl := hUc _ hs
      have h0 := hnn l hl
      have h1 : (0 : ℝ) ≤ ((Finsupp.degree m : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : φ l + ((Finsupp.degree m : ℕ) : ℝ) ≤ ρ u := hle
      have h3 : ((Finsupp.degree m : ℕ) : ℝ) ≤ (⌈ρ u⌉₊ : ℝ) :=
        (by linarith : ((Finsupp.degree m : ℕ) : ℝ) ≤ ρ u).trans (Nat.le_ceil _)
      exact ⟨φ l, ⟨l, ⟨hl, by linarith⟩, rfl⟩, ((Finsupp.degree m : ℕ) : ℝ),
        ⟨Finsupp.degree m, Set.mem_Iic.mpr (by exact_mod_cast h3), rfl⟩, rfl⟩
    obtain ⟨_, ⟨s₀, ⟨h₀, hle₀⟩, rfl⟩, hmin⟩ :=
      Set.exists_min_image _ (fun x : ℝ => x) hfin ⟨_, u, ⟨hu, le_rfl⟩, rfl⟩
    refine ⟨s₀, h₀, fun s hs => ?_⟩
    rcases le_total (ρ s) (ρ u) with h | h
    · exact hmin _ ⟨s, ⟨hs, h⟩, rfl⟩
    · exact hle₀.trans h

/-- On a monoid in which every element has only finitely many decompositions into nonzero elements,
every function with values in the natural numbers is bounded, away from zero, by a superadditive
function which vanishes at zero: the maximum over all decompositions. -/
theorem exists_superadditive_majorant {C : Type*} [AddCommMonoid C] (S : AddSubmonoid C)
    (ρ : C →+ ℝ) (hρ : ∀ x ∈ S, x ≠ 0 → 0 < ρ x)
    (hS : ∀ x ∈ S, {fs : List C | (∀ y ∈ fs, y ∈ S ∧ y ≠ 0) ∧ fs.sum = x}.Finite) (f : C → ℕ) :
    ∃ g : C → ℕ, g 0 = 0 ∧ (∀ x ∈ S, x ≠ 0 → f x ≤ g x) ∧
      ∀ x ∈ S, ∀ y ∈ S, g x + g y ≤ g (x + y) := by
  classical
  let g : C → ℕ := fun x =>
    if h : x ∈ S then (hS x h).toFinset.sup fun fs => (fs.map f).sum else 0
  have hle : ∀ x (_ : x ∈ S) (fs : List C), (∀ y ∈ fs, y ∈ S ∧ y ≠ 0) → fs.sum = x →
      (fs.map f).sum ≤ g x := fun x h fs h1 h2 => by
    show _ ≤ dite _ _ _
    rw [dite_eq_left h]
    exact Finset.le_sup (f := fun fs : List C => (fs.map f).sum)
      ((hS x h).mem_toFinset.mpr ⟨h1, h2⟩)
  have hex : ∀ x ∈ S, ∃ fs : List C, (∀ y ∈ fs, y ∈ S ∧ y ≠ 0) ∧ fs.sum = x ∧
      (fs.map f).sum = g x := fun x h => by
    have hne : (hS x h).toFinset.Nonempty := by
      by_cases hx : x = 0
      · exact ⟨[], (hS x h).mem_toFinset.mpr
          ⟨fun y hy => absurd hy List.not_mem_nil, hx.symm⟩⟩
      · exact ⟨[x], (hS x h).mem_toFinset.mpr
          ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨h, hx⟩, List.sum_singleton⟩⟩
    obtain ⟨fs, hfs, heq⟩ := Finset.exists_mem_eq_sup _ hne fun fs : List C => (fs.map f).sum
    obtain ⟨h1, h2⟩ := (hS x h).mem_toFinset.mp hfs
    refine ⟨fs, h1, h2, ?_⟩
    show _ = dite _ _ _
    rw [dite_eq_left h]
    exact heq.symm
  refine ⟨g, ?_, fun x h hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨fs, h1, h2, h3⟩ := hex 0 S.zero_mem
    have hnil : fs = [] := by
      cases fs with
      | nil => rfl
      | cons y t =>
        exfalso
        have h6 : 0 ≤ ρ t.sum := by
          rw [map_list_sum]
          refine List.sum_nonneg fun z hz => ?_
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
          have h7 := h1 w (List.mem_cons_of_mem _ hw)
          exact (hρ w h7.1 h7.2).le
        have h4 := congrArg ρ h2
        rw [List.sum_cons, map_add, map_zero] at h4
        have h5 := hρ y (h1 y List.mem_cons_self).1 (h1 y List.mem_cons_self).2
        linarith
    rw [← h3, hnil]
    rfl
  · have h1 := hle x h [x] (fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨h, hx⟩)
      List.sum_singleton
    rwa [List.map_singleton, List.sum_singleton] at h1
  · obtain ⟨fs, h1, h2, h3⟩ := hex x hx
    obtain ⟨gs, k1, k2, k3⟩ := hex y hy
    rw [← h3, ← k3, ← List.sum_append, ← List.map_append]
    exact hle (x + y) (S.add_mem hx hy) (fs ++ gs)
      (fun z hz => (List.mem_append.mp hz).elim (h1 z) (k1 z)) (by rw [List.sum_append, h2, k2])

end HodgeAtoms
