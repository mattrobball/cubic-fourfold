module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Group.Commute.Units

public section
namespace HodgeAtoms

/-- For the moving cotangent class divided by lambda, the inverse weight times the
class differs from one by a nilpotent. All its bilateral moments then satisfy the
same recurrence after applying any complex linear pushforward. -/
theorem bigJFixed_moving_recurrence {R : Type*} [Ring R] [Algebra ℂ R]
    (u : Rˣ) (a : ℂ) (m : ℕ) (h : (1 - a • (u : R)) ^ m = 0) :
    ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ {M : Type} [AddCommGroup M] [Module ℂ M]
      (P : R →ₗ[ℂ] M) (k : ℤ),
      P (↑(u ^ (-k - 1)) : R) =
        ∑ j ∈ s, c j • P (↑(u ^ (-(k - ((j : ℤ) + 1)) - 1)) : R) := by
  let p : Polynomial ℂ :=
    (∑ i ∈ Finset.range m, (1 - Polynomial.C a * Polynomial.X) ^ i) * Polynomial.C a
  have hp : Polynomial.aeval (u : R) p * (u : R) = 1 := by
    simp only [p, map_mul, map_sum, map_pow, map_sub, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X, mul_assoc, ← Algebra.smul_def]
    have he := geom_sum_mul_neg (1 - a • (u : R)) m
    rwa [sub_sub_cancel, h, sub_zero] at he
  refine ⟨Finset.range (p.natDegree + 1), p.coeff, ?_⟩
  intro M _ _ P k
  have ht := congrArg (fun x : R => P (x * ↑(u ^ (-k - 1)))) hp
  simp only [one_mul, Polynomial.aeval_eq_sum_range, Finset.sum_mul, smul_mul_assoc,
    map_sum, map_smul] at ht
  refine ht.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← pow_succ, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
    show ((↑(j+1) : ℤ) + (-k - 1)) = -(k - ((j : ℤ) + 1)) - 1 by omega]

/-- Substitution of the negative fixed cotangent class into the regular expansion of
the moving branch gives the inverse smoothing factor. The class at the moving end
is a unit, and the two classes commute in the ring on the gluing space. -/
theorem bigJFixed_smoothing {R : Type*} [Ring R] (u : Rˣ) (ψ : R) (m : ℕ)
    (hn : ψ ^ m = 0) (hc : Commute ψ (u : R)) :
    (-(∑ j ∈ Finset.range m, (-ψ) ^ j * (↑(u ^ (-(j : ℤ) - 1)) : R))) *
      (-ψ - (u : R)) = 1 := by
  let x : R := -ψ * ↑u⁻¹
  have hx : x ^ m = 0 := by
    dsimp [x]
    rw [hc.neg_left.units_inv_right.mul_pow, neg_pow, hn, mul_zero, zero_mul]
  have ht (j : ℕ) : (-ψ) ^ j * (↑(u ^ (-(j : ℤ) - 1)) : R) = x ^ j * ↑u⁻¹ := by
    dsimp [x]
    rw [hc.neg_left.units_inv_right.mul_pow, mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← pow_succ, inv_pow, ← zpow_natCast, ← zpow_neg,
      show -(↑(j+1) : ℤ) = -(j : ℤ) - 1 by omega]
  simp_rw [ht]
  rw [← Finset.sum_mul, neg_mul, mul_assoc, mul_sub, hc.neg_left.units_inv_right.eq.symm,
    Units.inv_mul, geom_sum_mul, hx, zero_sub, neg_neg]

end HodgeAtoms
