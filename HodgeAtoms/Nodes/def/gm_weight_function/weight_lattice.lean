module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Weights trivial on the common kernel of given weights

A weight of the multiplicative group which is trivial on the common kernel of a finite family of
weights is an integral combination of them.
-/

public section

namespace HodgeAtoms

/-- For every integer `n` there is a unit `t` such that `t ^ d = 1` exactly for the multiples `d`
of `n`. -/
theorem exists_unit_zpow_eq_one_iff_dvd (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (n : ℤ) : ∃ t : Kˣ, ∀ d : ℤ, t ^ d = 1 ↔ n ∣ d := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨Units.mk0 2 two_ne_zero, fun d => ?_⟩
    rw [zero_dvd_iff]
    constructor
    · intro h
      have h1 : ((2 : ℚ) ^ d : K) = 1 := by
        have h5 := congrArg Units.val h
        simpa using h5
      have h2 : (2 : ℚ) ^ d = (2 : ℚ) ^ (0 : ℤ) := by
        rw [zpow_zero]
        exact_mod_cast h1
      exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) h2
    · rintro rfl
      exact zpow_zero _
  · have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
    have : NeZero (n.natAbs : K) := ⟨Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n.natAbs
    obtain ⟨t, rfl⟩ := hζ.isUnit (Int.natAbs_ne_zero.mpr hn)
    refine ⟨t, fun d => ?_⟩
    have ht : IsPrimitiveRoot t n.natAbs := IsPrimitiveRoot.coe_units_iff.mp hζ
    rw [ht.zpow_eq_one_iff_dvd, Int.natAbs_dvd]

/-- If the units on which the weights `w k`, for `k ∈ I`, are trivial are killed by the weight `a`,
then `a` is an integral combination of the `w k`, for `k ∈ I`. -/
theorem exists_sum_eq_of_forall_zpow_eq_one (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    {n : Type*} [Fintype n] (w : n → ℤ) (I : Set n) (a : ℤ)
    (h : ∀ t : Kˣ, (∀ k ∈ I, t ^ w k = 1) → t ^ a = 1) :
    ∃ u : n → ℤ, (∀ k, k ∉ I → u k = 0) ∧ a = ∑ k, u k * w k := by
  classical
  let v : n → ℤ := fun k => if k ∈ I then w k else 0
  let S : Submodule ℤ ℤ := Submodule.span ℤ (Set.range v)
  obtain ⟨t, ht⟩ := exists_unit_zpow_eq_one_iff_dvd K (Submodule.IsPrincipal.generator S)
  have hS : ∀ x, x ∈ S ↔ Submodule.IsPrincipal.generator S ∣ x := fun x => by
    rw [Submodule.IsPrincipal.mem_iff_eq_smul_generator S]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.trans (mul_comm _ _)⟩,
      fun ⟨s, hs⟩ => ⟨s, hs.trans (mul_comm _ _)⟩⟩
  have ha : a ∈ S := (hS a).mpr ((ht a).mp (h t fun k hk => (ht _).mpr ((hS _).mp
    (Submodule.subset_span ⟨k, ite_eq_left hk⟩))))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ha
  refine ⟨fun k => if k ∈ I then c k else 0, fun k hk => ite_eq_right hk, hc.symm.trans ?_⟩
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ I
  · simp only [v, hk, ite_true, smul_eq_mul]
  · simp only [v, hk, ite_false, smul_eq_mul, mul_zero, zero_mul]

end HodgeAtoms
