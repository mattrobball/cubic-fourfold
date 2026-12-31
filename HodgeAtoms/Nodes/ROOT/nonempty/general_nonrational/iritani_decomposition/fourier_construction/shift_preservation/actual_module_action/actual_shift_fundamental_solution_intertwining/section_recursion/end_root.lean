module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

namespace HodgeAtoms

/-- A root of two for a nontrivial character avoids the kernel of every other
nontrivial character of the one-dimensional torus. -/
theorem seidelEndRoot (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) :
    ∃ σ : ℂˣ, σ ^ n = Units.mk0 2 (by norm_num) ∧ σ ^ m ≠ 1 := by
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (Int.natAbs_pos.mpr hn)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (Int.natAbs_ne_zero.mpr hn)] at hz
    exact u.ne_zero hz.symm
  have hp : (Units.mk0 z hz0) ^ n.natAbs = u := Units.ext (by simpa using hz)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂˣ, σ ^ n = u := by
    rcases lt_or_gt_of_ne hn with h | h
    · refine ⟨(Units.mk0 z hz0)⁻¹, ?_⟩
      rw [inv_zpow, ← zpow_neg, ← Int.ofNat_natAbs_of_nonpos h.le, zpow_natCast, hp]
    · exact ⟨Units.mk0 z hz0, by rw [← zpow_natCast, Int.natAbs_of_nonneg h.le] at hp; exact hp⟩
  refine ⟨σ, hσ, fun he => hm ?_⟩
  have hu : u ^ m = 1 := by
    rw [← hσ, ← zpow_mul, mul_comm, zpow_mul, he, one_zpow]
  have hc : (2 : ℂ) ^ m = 1 := by simpa [u] using congrArg Units.val hu
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  simpa using congrArg norm hc

end HodgeAtoms
