module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_fibres
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

public section
namespace HodgeAtoms
open Finset
variable {R : Type} [Ring R] [Algebra ℂ R]

/-- A twisted ordered product transforms by the sum of its letters' degrees. -/
theorem bigJFixed_word_twist (T : ℤ → R →ₐ[ℂ] R) {m : ℕ} (w : Fin m → ℕ)
    (c : Fin m → R) (hc : ∀ i r, T r (c i) = ((-1 : ℂ) ^ (r * (w i : ℤ))) • c i)
    (p : Fin m → ℤ) (r : ℤ) :
    T r (List.ofFn fun i => T (p i) (c i)).prod =
      ((-1 : ℂ) ^ (r * (∑ i, w i : ℕ))) • (List.ofFn fun i => T (p i) (c i)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.prod_cons,map_mul,ih (fun i => w i.succ)
      (fun i => c i.succ) (fun i => hc i.succ) (fun i => p i.succ),
      Fin.sum_univ_succ,Nat.cast_add,mul_add,zpow_add₀ (by simp),← smul_mul_smul_comm,
      hc, map_smul, hc, smul_comm]

/-- The single moving leg expansion, including the minus sign of the branch and
the Koszul twist of the output test. -/
theorem bigJFixed_leg_eval {A W I : Type} [CommRing A] [Algebra ℂ A] [Fintype W] [Fintype I]
    (a : A →ₐ[ℂ] R) (T : ℤ → R →ₐ[ℂ] R)
    (ha : ∀ r x, T r (a x) = a x) (Q : R) (hQ : ∀ r, T r Q = Q)
    (w : W → ℕ) (δ : I → ℕ) (c : W → R)
    (hc : ∀ i r, T r (c i) = ((-1 : ℂ) ^ (r * (w i : ℤ))) • c i)
    (D : W → I → A) (hD : ∀ i l, D i l ≠ 0 → Even (w i + δ l))
    (u : I → A) (t K : ℕ) :
    -(∑ l, T (δ l) (((-1 : ℂ)^K • Q) * ∑ i, c i * a (D i l)) * a (u l)) =
      ((-1 : ℂ)^(t+K)) • (Q * ∑ i, c i * a (((-1 : A)^(t+1)) *
        ∑ l, (-1 : A)^(δ l) * D i l * u l)) := by
  have sign (i : W) (l : I) (h : D i l ≠ 0) :
      (-1 : ℂ)^((δ l : ℤ) * (w i : ℤ)) = (-1 : ℂ)^(δ l) := by
    rw [← Nat.cast_mul, zpow_natCast]
    obtain ⟨b,hb⟩ := hD i l h
    rcases Nat.even_or_odd (δ l) with e|e
    · rw [e.neg_one_pow,(e.mul_right _).neg_one_pow]
    · have ew : Odd (w i) := by rw [Nat.odd_iff] at *; omega
      rw [e.neg_one_pow,(e.mul ew).neg_one_pow]
  have pow (b : ℕ) (x : A) : (-1 : A)^b * x = ((-1 : ℂ)^b) • x := by
    simp [Algebra.smul_def]
  simp only [map_mul, map_sum, map_smul, hQ, ha, mul_sum, sum_mul, ← sum_neg_distrib,
    Finset.smul_sum, pow]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  by_cases h : D i l = 0
  · simp [h]
  rw [hc, sign i l h]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,pow_add,pow_one]
  rw [← neg_smul]
  congr 1
  have ht : ((-1 : ℂ)^t)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  calc
    _ = -((-1 : ℂ) ^ δ l * (-1) ^ K) * ((-1 : ℂ)^t)^2 := by rw [ht, mul_one]
    _ = _ := by ring

end HodgeAtoms
