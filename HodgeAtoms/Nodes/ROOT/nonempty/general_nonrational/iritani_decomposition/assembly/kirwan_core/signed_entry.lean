module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Algebra.Ring.Commute

public section

namespace HodgeAtoms

open TauCeti

/-- On a loop entry supported in parity b, the coefficientwise row sign is a constant sign. -/
theorem signedLoopEntry_iff {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) (b : ZMod 2) (q : ℕ)
    (F G : NovikovSeries (SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))) _ e)
    (h : ∀ d n k z, (((F.coeff d).coeff n).coeff k).coeff z ≠ 0 →
      (oddDegree p n : ZMod 2) = b) :
    G = (-1) ^ (b.val * (q : ZMod 2).val) * F ↔
      ∀ d n k z, (((G.coeff d).coeff n).coeff k).coeff z =
        (-1 : ℂ) ^ (oddDegree p n * q) * (((F.coeff d).coeff n).coeff k).coeff z := by
  have hs (d n k z) :
      ((((((-1) ^ (b.val * (q : ZMod 2).val) * F).coeff d).coeff n).coeff k).coeff z) =
        (-1 : ℂ) ^ (oddDegree p n * q) * (((F.coeff d).coeff n).coeff k).coeff z := by
    have hc (m : ℕ) : (((((-1) ^ m * F).coeff d).coeff n).coeff k).coeff z =
        (-1 : ℂ) ^ m * (((F.coeff d).coeff n).coeff k).coeff z := by
      induction m with
      | zero => simp
      | succ m ih =>
        have step {A : Type} [Ring A] (x : A) :
            (-1) ^ (m+1) * x = -((-1) ^ m * x) := by
          rw [pow_succ', mul_assoc, neg_one_mul]
        rw [step F, NovikovSeries.coeff_neg, SuperMvPowerSeries.coeff_neg,
          HahnSeries.coeff_neg, step, ← ih]
        rfl
    rw [hc]
    by_cases hz : (((F.coeff d).coeff n).coeff k).coeff z = 0
    · rw [hz, mul_zero, mul_zero]
    rw [← h d n k z hz, ZMod.val_natCast, ZMod.val_natCast,
      neg_one_pow_eq_pow_mod_two (oddDegree p n * q), Nat.mul_mod,
      ← neg_one_pow_eq_pow_mod_two]
  constructor
  · rintro rfl
    exact hs
  · intro he
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext_of_oddSquarefree fun n _ =>
      HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_)
    exact (he d n k z).trans (hs d n k z).symm

end HodgeAtoms
