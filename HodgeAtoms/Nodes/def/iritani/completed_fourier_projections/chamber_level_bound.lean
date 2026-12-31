module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Elements of a chamber cone of bounded energy do not lie in a deep level. -/
@[blueprint "fourier_chamber_level_bound"]
theorem fourierChamber_level_bound {N : Type} [AddCommGroup N] (C : AddSubmonoid (N × (Fin 3 → ℤ)))
    (s q : N × (Fin 3 → ℤ)) (hs : s ∈ C) (hq : q ∈ C) (hs0 : s ≠ 0) (hq0 : q ≠ 0)
    (e : N × (Fin 3 → ℤ) →+ ℝ) (he : ∀ l ∈ C, l ≠ 0 → 0 < e l) (cut : ℕ) :
    ∃ k : ℕ, ∀ l, e l < cut → ∀ i j : ℕ, k ≤ i + j → l - (i • s + j • q) ∉ C := by
  have h1 := he s hs hs0
  have h2 := he q hq hq0
  obtain ⟨k, hk⟩ := exists_nat_gt ((cut : ℝ) / min (e s) (e q))
  have h3 : 0 < min (e s) (e q) := lt_min h1 h2
  refine ⟨k, fun l hl i j hij hmem => ?_⟩
  have h4 : 0 ≤ e (l - (i • s + j • q)) := by
    by_cases h0 : l - (i • s + j • q) = 0
    · rw [h0, map_zero]
    · exact (he _ hmem h0).le
  rw [map_sub, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h4
  have h5 : (cut : ℝ) < k * min (e s) (e q) := by rwa [div_lt_iff₀ h3] at hk
  have h6 : (k : ℝ) ≤ (i : ℝ) + j := by exact_mod_cast hij
  have h7 : (i : ℝ) * min (e s) (e q) ≤ i * e s :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg i)
  have h8 : (j : ℝ) * min (e s) (e q) ≤ j * e q :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg j)
  have h9 : (k : ℝ) * min (e s) (e q) ≤ ((i : ℝ) + j) * min (e s) (e q) :=
    mul_le_mul_of_nonneg_right h6 h3.le
  rw [add_mul] at h9
  linarith

end HodgeAtoms
