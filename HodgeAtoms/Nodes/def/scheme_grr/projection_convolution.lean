module

public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.Algebra.Module.End

public noncomputable section
open PowerSeries

namespace HodgeAtoms.SchemeGRR

theorem projectionConvolution {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (p n : ℕ)
    (A : ℕ → Module.End ℚ V) (B : ℕ → Module.End ℚ W)
    (H : Module.End ℚ V) (f : V →ₗ[ℚ] W) (x : V) (y : W)
    (a b : PowerSeries ℚ)
    (hf : ∀ i z, f (A i z) = B i (f z))
    (hh : ∀ j : ℕ, f ((H ^ j) x) = if j = n then y else 0) :
    f (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p+n),
      (∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.1,
        A r.1 * (coeff r.2 a • H ^ r.2)) ((coeff q.2 b • H ^ q.2) x)) =
    coeff n (a*b) • B p y := by
  have hpow : ∀ u v : ℕ, (H ^ (u + v)) x = (H ^ u) ((H ^ v) x) := by
    intro u v
    rw [pow_add, Module.End.mul_apply]
  have hterm : ∀ q r : ℕ × ℕ,
      f ((A r.1 * (coeff r.2 a • H ^ r.2)) ((coeff q.2 b • H ^ q.2) x))
        = (coeff r.2 a * coeff q.2 b) • B r.1 (if r.2 + q.2 = n then y else 0) := by
    intro q r
    have e : f ((A r.1 * (coeff r.2 a • H ^ r.2)) ((coeff q.2 b • H ^ q.2) x))
        = (coeff r.2 a * coeff q.2 b) • B r.1 (f ((H ^ r.2) ((H ^ q.2) x))) := by
      simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, smul_smul, hf]
      rw [mul_comm (coeff q.2 b) (coeff r.2 a)]
    rw [e, ← hpow, hh]
  have hzero : ∀ q r : ℕ × ℕ, r.2 + q.2 ≠ n →
      (coeff r.2 a * coeff q.2 b) • B r.1 (if r.2 + q.2 = n then y else 0) = 0 := by
    intro q r hne
    rw [if_neg hne, map_zero, smul_zero]
  have hinner : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (p + n),
      (∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.1,
        f ((A r.1 * (coeff r.2 a • H ^ r.2)) ((coeff q.2 b • H ^ q.2) x)))
      = if p ≤ q.1 then (coeff (q.1 - p) a * coeff (p + n - q.1) b) • B p y else 0 := by
    intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases hle : p ≤ q.1
    · rw [if_pos hle]
      have hstar : (p, q.1 - p) ∈ Finset.HasAntidiagonal.antidiagonal q.1 := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        exact Nat.add_sub_cancel' hle
      refine (Finset.sum_congr rfl fun r _ => hterm q r).trans ?_
      rw [Finset.sum_eq_single (p, q.1 - p)]
      · have hsum : q.1 - p + q.2 = n := by omega
        have hq2 : q.2 = p + n - q.1 := by omega
        rw [if_pos hsum, hq2]
      · intro r hr hrne
        have hr' : r.1 + r.2 = q.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
        refine hzero q r ?_
        intro hsum
        apply hrne
        apply Prod.ext <;> dsimp only <;> omega
      · intro hnot
        exact absurd hstar hnot
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr' : r.1 + r.2 = q.1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
      rw [hterm q r]
      refine hzero q r ?_
      intro hsum
      omega
  rw [map_sum]
  have hstep1 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p + n),
        f ((∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.1,
          A r.1 * (coeff r.2 a • H ^ r.2)) ((coeff q.2 b • H ^ q.2) x)))
      = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p + n),
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.1,
          f ((A r.1 * (coeff r.2 a • H ^ r.2)) ((coeff q.2 b • H ^ q.2) x)) :=
    Finset.sum_congr rfl fun q _ => by rw [LinearMap.sum_apply, map_sum]
  rw [hstep1, Finset.sum_congr rfl hinner]
  have hstep3 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p + n),
        if p ≤ q.1 then (coeff (q.1 - p) a * coeff (p + n - q.1) b) • B p y else 0)
      = ∑ i ∈ Finset.range (p + n).succ,
        if p ≤ i then (coeff (i - p) a * coeff (p + n - i) b) • B p y else 0 :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => if p ≤ i then (coeff (i - p) a * coeff (p + n - i) b) • B p y else 0)
      (p + n)
  rw [hstep3]
  have hsub : Finset.Ico p (p + n).succ ⊆ Finset.range (p + n).succ := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.mpr hi.2
  have hzero' : ∀ i ∈ Finset.range (p + n).succ, i ∉ Finset.Ico p (p + n).succ →
      (if p ≤ i then (coeff (i - p) a * coeff (p + n - i) b) • B p y else 0) = 0 := by
    intro i hi hnot
    have hi' : i < (p + n).succ := Finset.mem_range.mp hi
    have hnp : ¬ p ≤ i := by
      intro hle
      exact hnot (Finset.mem_Ico.mpr ⟨hle, hi'⟩)
    rw [if_neg hnp]
  rw [(Finset.sum_subset hsub hzero').symm]
  have hstep5 : (∑ i ∈ Finset.Ico p (p + n).succ,
        if p ≤ i then (coeff (i - p) a * coeff (p + n - i) b) • B p y else 0)
      = ∑ i ∈ Finset.Ico p (p + n).succ,
        (coeff (i - p) a * coeff (p + n - i) b) • B p y :=
    Finset.sum_congr rfl fun i hi => by
      rw [if_pos (Finset.mem_Ico.mp hi).1]
  rw [hstep5, Finset.sum_Ico_eq_sum_range]
  have hlen : (p + n).succ - p = n.succ := by omega
  rw [hlen]
  have hcoeff : (∑ k ∈ Finset.range n.succ, coeff k a * coeff (n - k) b)
      = coeff n (a * b) :=
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i a * coeff j b) n).symm.trans
      (PowerSeries.coeff_mul n a b).symm
  have hstep6 : (∑ k ∈ Finset.range n.succ,
        (coeff (p + k - p) a * coeff (p + n - (p + k)) b) • B p y)
      = ∑ k ∈ Finset.range n.succ, (coeff k a * coeff (n - k) b) • B p y := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by
      have hkm := Finset.mem_range.mp hk
      omega
    have e2 : p + n - (p + k) = n - k := by omega
    rw [show p + k - p = k by omega, e2]
  exact hstep6.trans (by rw [← Finset.sum_smul, hcoeff])

end HodgeAtoms.SchemeGRR
