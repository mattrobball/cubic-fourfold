module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice

public section

namespace HodgeAtoms

/-- An additive real weight with finite strict sublevels is nonnegative, and
its weak sublevels are finite. -/
@[blueprint "additive_weight_finite_sublevel_nonneg"]
theorem additiveWeightFiniteSublevelNonneg {M : Type*} [AddCommMonoid M] (W : M →+ ℝ)
    (hfinite : ∀ B : ℝ, {c | W c < B}.Finite) :
    (∀ c, 0 ≤ W c) ∧ ∀ B : ℝ, {c | W c ≤ B}.Finite := by
  refine ⟨fun c => ?_, fun B => ?_⟩
  · by_contra hneg
    have hneg : W c < 0 := not_le.mp hneg
    obtain ⟨b, hb⟩ := ((hfinite 1).image W).bddBelow
    obtain ⟨n, hn⟩ := exists_nat_gt (b / W c)
    have hmem : n • c ∈ {x | W x < 1} := by
      have hle : (n : ℝ) * W c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hneg.le
      have hW : W (n • c) = (n : ℝ) * W c := by
        rw [map_nsmul, nsmul_eq_mul]
      show W (n • c) < 1
      rw [hW]
      exact lt_of_le_of_lt hle zero_lt_one
    have hle := hb ⟨n • c, hmem, rfl⟩
    have hW : W (n • c) = (n : ℝ) * W c := by
      rw [map_nsmul, nsmul_eq_mul]
    rw [hW] at hle
    have hlt : (n : ℝ) * W c < b := (div_lt_iff_of_neg hneg).mp hn
    exact (lt_irrefl b (lt_of_le_of_lt hle hlt)).elim
  · exact (hfinite (B + 1)).subset (fun c hc => by
      show W c < B + 1
      have hc' : W c ≤ B := hc
      exact lt_of_le_of_lt hc' (lt_add_one B))

end HodgeAtoms
