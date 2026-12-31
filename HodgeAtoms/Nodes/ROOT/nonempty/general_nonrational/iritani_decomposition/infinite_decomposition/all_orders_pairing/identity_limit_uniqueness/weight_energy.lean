module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Basic.Finite.Prod

public section

namespace HodgeAtoms

/-- A positive additive real weight with finite sublevel sets on a monoid gives a superadditive
natural number for each element, which vanishes only at zero. -/
theorem exists_superadditive_energy {C : Type*} [AddCommMonoid C] (wt : C →+ ℝ)
    (hpos : ∀ c, c ≠ 0 → 0 < wt c) (hfin : ∀ B : ℝ, {c | wt c < B}.Finite) :
    ∃ energy : C → ℕ, (∀ a b, energy a + energy b ≤ energy (a + b)) ∧
      ∀ c, energy c = 0 → c = 0 := by
  have hnonneg : ∀ c, 0 ≤ wt c := fun c => by
    by_cases h : c = 0
    · rw [h, map_zero]
    · exact (hpos c h).le
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ c, c ≠ 0 → δ ≤ wt c := by
    by_cases h : ∀ c, c ≠ 0 → 1 ≤ wt c
    · exact ⟨1, one_pos, h⟩
    · push Not at h
      obtain ⟨c₀, hc₀, h₀⟩ := h
      obtain ⟨c₁, hc₁, h₁⟩ := Set.exists_min_image {c | wt c < 1 ∧ c ≠ 0} wt
        ((hfin 1).subset fun c hc => hc.1) ⟨c₀, h₀, hc₀⟩
      refine ⟨wt c₁, hpos c₁ hc₁.2, fun c hc => ?_⟩
      by_cases h1 : wt c < 1
      · exact h₁ c ⟨h1, hc⟩
      · exact hc₁.1.le.trans (not_lt.mp h1)
  refine ⟨fun c => ⌊wt c / δ⌋₊, fun a b => Nat.le_floor ?_, fun c hc => ?_⟩
  · rw [Nat.cast_add, map_add, add_div]
    exact add_le_add (Nat.floor_le (div_nonneg (hnonneg a) hδ.le))
      (Nat.floor_le (div_nonneg (hnonneg b) hδ.le))
  · by_contra h
    exact absurd ((one_le_div hδ).mpr (hmin c h)) (not_le.mpr (Nat.floor_eq_zero.mp hc))

/-- In a monoid with a nonnegative additive real weight with finite sublevel sets, every element is
a sum of two elements in finitely many ways. -/
theorem nonempty_hasAntidiagonal_of_weight {C : Type*} [AddCommMonoid C] (wt : C →+ ℝ)
    (hpos : ∀ c, c ≠ 0 → 0 < wt c) (hfin : ∀ B : ℝ, {c | wt c < B}.Finite) :
    Nonempty (Finset.HasAntidiagonal C) := by
  have hnonneg : ∀ c, 0 ≤ wt c := fun c => by
    by_cases h : c = 0
    · rw [h, map_zero]
    · exact (hpos c h).le
  have h : ∀ c : C, {p : C × C | p.1 + p.2 = c}.Finite := fun c => by
    refine ((hfin (wt c + 1)).prod (hfin (wt c + 1))).subset fun p hp => ?_
    have hp' : wt p.1 + wt p.2 = wt c := by rw [← map_add, show p.1 + p.2 = c from hp]
    have h1 := hnonneg p.1
    have h2 := hnonneg p.2
    exact ⟨show wt p.1 < wt c + 1 by linarith, show wt p.2 < wt c + 1 by linarith⟩
  exact ⟨⟨fun c => (h c).toFinset, fun {c p} => (h c).mem_toFinset⟩⟩

end HodgeAtoms
