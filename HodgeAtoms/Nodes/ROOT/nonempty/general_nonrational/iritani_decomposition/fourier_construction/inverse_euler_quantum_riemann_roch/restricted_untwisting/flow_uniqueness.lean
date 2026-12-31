module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_flow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- Splitting a sum over the powers of `z` in the operator into the part that keeps a mode
nonnegative and the part that makes it negative. -/
theorem sum_range_split_modes {M : Type*} [AddCommMonoid M] (N k : ℕ) (f : ℕ → M)
    (hf : ∀ j, N < j → f j = 0) :
    ∑ j ∈ Finset.range (N + 1), f j =
      ∑ k' ∈ Finset.range (k + 2), f (k + 1 - k') + ∑ q ∈ Finset.range N, f (k + 2 + q) := by
  have h1 : ∑ j ∈ Finset.range (N + 1), f j = ∑ j ∈ Finset.range (k + 2 + N), f j :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj =>
      hf j (by rw [Finset.mem_range] at hj; omega)
  rw [h1, Finset.sum_range_add, ← Finset.sum_range_reflect f (k + 2)]
  rfl

section Difference

variable {T : Type*} [Ring T] [Algebra ℂ T] {I : Type*} [Fintype I] {B : ℕ} {dg : I → ℤ}
  {P : ZMod 2 → AddSubgroup T}

/-- The difference between the negative modes of a solution `K` of the linear flow `D K = -p K` and
the series of word sums at the nonnegative modes of `K` satisfies a homogeneous linear equation. -/
theorem derivation_mode_difference (hP : IsSuperParity P) (D : T →ₗ[ℂ] T)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) (hDP : ∀ a x, x ∈ P a → D x ∈ P a)
    (N : ℕ) (p : ℕ → I → I → T) (hpN : ∀ j a b, N < j → p j a b = 0)
    (hpc : ∀ j a b s, p j a b * s = s * p j a b) (hp0 : ∀ j a b, p j a b ∈ P 0)
    (hpp : ∀ j a b, p j a b ≠ 0 → (dg a : ZMod 2) = dg b)
    (e : I → T) (hec : ∀ b s, e b * s = s * e b) (heD : ∀ b, D (e b) = 0)
    (heP : ∀ b, e b ∈ P (dg b)) (hee : ∀ b, e b ≠ 0 → (dg b : ZMod 2) = 0)
    (K : ℤ → I → T) (hKP : ∀ k a, K k a ∈ P (dg a))
    (hDK : ∀ k a, D (K k a) =
      -∑ j ∈ Finset.range (N + 1), ∑ b, p j a b * K (k + 1 - (j : ℤ)) b)
    (C : ∀ m, (Fin m → Fin B × I) → ℕ × I → T) (hCc : ∀ m w o s, C m w o * s = s * C m w o)
    (hsym : ∀ m o, IsSuperSymmetric (fun l : Fin B × I => dg l.2) fun w => C m w o)
    (hCp : ∀ m w o, C m w o ≠ 0 →
      (Odd (oddCount ((fun l : Fin B × I => dg l.2) ∘ w)) ↔ Odd (dg o.2)))
    (hB : 0 < B) (hCB : ∀ m (w : Fin m → Fin B × I) o r, B ≤ ((w r).1 : ℕ) + 1 → C m w o = 0)
    (τ : Fin B × I → T)
    (hτ : ∀ l, τ l = ((-1 : ℤ) ^ (l.1 : ℕ)) •
      (K ((l.1 : ℕ) : ℤ) l.2 - if (l.1 : ℕ) = 1 then e l.2 else 0))
    (L : ℕ) (hL : 1 ≤ L) (hnil : ∀ l : List (Fin B × I), L ≤ l.length → (l.map τ).prod = 0)
    (v₀ : Fin B × I → T)
    (hv₀ : ∀ l, v₀ l = ((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • ∑ b, p l.1 l.2 b * e b)
    (M : Fin B × I → Fin B × I → T)
    (hM : ∀ a b, M a b = if (b.1 : ℕ) ≤ a.1 + 1 then
      ((-1 : ℤ) ^ ((a.1 : ℕ) + b.1)) • p (a.1 + 1 - b.1) a.2 b.2 else 0)
    (A : ∀ i, (Fin i → Fin B × I) → Fin B × I → T)
    (hA : ∀ i w l, A i w l = ∑ x ∈ Finset.range N ×ˢ Finset.univ,
      (((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • p (l.1 + 2 + x.1) l.2 x.2) * C i w x)
    (R : ℕ × I → ℕ × I → T)
    (hR : ∀ i o, R i o = if o.1 = 0 ∧ i.1 = 0 then 0 else -p i.1 o.2 i.2)
    (U : Fin B × I → ℕ × I → T)
    (hU : ∀ l o, U l o = if (l.1 : ℕ) = 0 ∧ o.1 = 0 then -p 0 o.2 l.2 else 0)
    (hflow : ∀ m, m ≤ L → ∀ w o, D (C m w o) =
      -(∑ l, v₀ l * C (m + 1) (Fin.cons l w) o) +
      (∑ r, ∑ a, M a (w r) * C m (Function.update w r a) o) +
      (∑ i ∈ Finset.range (N + 1) ×ˢ Finset.univ, R i o * C m w (o.1 + i.1 - 1, i.2)) -
      (∑ Y : Finset (Fin m),
        ((-1 : ℤ) ^ inversionCount ((fun l : Fin B × I => dg l.2) ∘ w) Y Yᶜ) • ∑ l,
          A Y.card (fun i => w (Y.orderEmbOfFin rfl i)) l *
            C (Yᶜ.card + 1) (Fin.cons l fun i => w (Yᶜ.orderEmbOfFin rfl i)) o) +
      ∑ r : Fin m, if m = 1 then U (w r) o else 0)
    (E : ℕ × I → T) (hE : ∀ o, E o = K (-(o.1 : ℤ) - 1) o.2 -
      wordSeries (fun l : Fin B × I => dg l.2) L (fun m w => C m w o) τ) (o : ℕ × I) :
    D (E o) = (∑ i ∈ Finset.range (N + 1) ×ˢ Finset.univ, R i o * E (o.1 + i.1 - 1, i.2)) -
      wordSeriesInsert (fun l : Fin B × I => dg l.2) L (fun m w => C m w o) τ
        (fun l => ((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • ∑ x ∈ Finset.range N ×ˢ Finset.univ,
          p (l.1 + 2 + x.1) l.2 x.2 * E x) := by
  classical
  have hodd : ∀ a b : ℤ, (a : ZMod 2) = b → (Odd a ↔ Odd b) := fun a b h => by
    rw [← ZMod.intCast_eq_one_iff_odd, ← ZMod.intCast_eq_one_iff_odd, h]
  have hzc : ∀ (z : ℤ) (x s : T), x * s = s * x → (z • x) * s = s * (z • x) := fun z x s h => by
    rw [smul_mul_assoc, mul_smul_comm, h]
  have hτP : ∀ l, τ l ∈ P (dg l.2) := fun l => by
    rw [hτ]
    refine zsmul_mem (sub_mem (hKP _ _) ?_) _
    split_ifs
    · exact heP _
    · exact zero_mem _
  have hMc : ∀ a b s, M a b * s = s * M a b := fun a b s => by
    rw [hM]
    split_ifs
    · exact hzc _ _ _ (hpc _ _ _ _)
    · simp
  have hMne : ∀ a b, M a b ≠ 0 → (dg a.2 : ZMod 2) = dg b.2 := fun a b h => by
    rw [hM] at h
    split_ifs at h
    · exact hpp _ _ _ fun h0 => h (by rw [h0, smul_zero])
    · exact absurd rfl h
  have hv₀c : ∀ a s, v₀ a * s = s * v₀ a := fun a s => by
    rw [hv₀]
    refine hzc _ _ _ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, hec, ← mul_assoc, hpc, mul_assoc]
  have hv₀p : ∀ a, v₀ a ≠ 0 → ¬ Odd (dg a.2) := fun a h ho => by
    refine h ?_
    rw [hv₀, Finset.sum_eq_zero, smul_zero]
    intro b _
    by_contra h1
    have h2 := hpp _ _ _ (left_ne_zero_of_mul h1)
    rw [hee b (right_ne_zero_of_mul h1), ZMod.intCast_eq_one_iff_odd.mpr ho] at h2
    exact one_ne_zero h2
  have hMt : ∀ a, ∑ b, M a b * τ b ∈ P (dg a.2) := fun a => by
    refine sum_mem fun b _ => ?_
    by_cases h : M a b = 0
    · rw [h, zero_mul]; exact zero_mem _
    · have h1 : M a b ∈ P 0 := by
        rw [hM]
        split_ifs
        · exact zsmul_mem (hp0 _ _ _) _
        · exact zero_mem _
      have h2 := hP.mul_mem _ _ _ _ h1 (hτP b)
      rwa [zero_add, ← hMne a b h] at h2
  have hAc : ∀ i w l s, A i w l * s = s * A i w l := fun i w l s => by
    rw [hA, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, hCc, ← mul_assoc, hzc _ _ _ (hpc _ _ _ _), mul_assoc]
  have hAp : ∀ i w l, A i w l ≠ 0 →
      (Odd (oddCount ((fun l : Fin B × I => dg l.2) ∘ w)) ↔ Odd (dg l.2)) := fun i w l h => by
    rw [hA] at h
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : p (l.1 + 2 + x.1) l.2 x.2 ≠ 0 := fun h0 =>
      left_ne_zero_of_mul hx (by rw [h0, smul_zero])
    exact (hCp _ _ _ (right_ne_zero_of_mul hx)).trans (hodd _ _ (hpp _ _ _ h1).symm)
  have hRc : ∀ i o s, R i o * s = s * R i o := fun i o s => by
    rw [hR]
    split_ifs
    · simp
    · rw [neg_mul, mul_neg, hpc]
  have hDτ : ∀ l, D (τ l) ∈ P (dg l.2) := fun l => hDP _ _ (hτP l)
  have hN := derivation_wordSeries hP D L hD C hsym v₀ M hMc hv₀c hv₀p
    (fun a b h => hodd _ _ (hMne a b h)) A hAc hAp R
    (fun _ => Finset.range (N + 1) ×ˢ Finset.univ) (fun i o => (o.1 + i.1 - 1, i.2)) hRc U hflow
    τ hτP hDτ hMt hL hnil o
  -- the insertion vector
  have hins : wordSeriesInsert (fun l : Fin B × I => dg l.2) L (fun m w => C m w o) τ
      ((fun l => D (τ l)) + -v₀ + (fun a => ∑ b, M a b * τ b) +
        -(fun l => wordSeries (fun l : Fin B × I => dg l.2) L (fun m w => A m w l) τ)) =
      wordSeriesInsert (fun l : Fin B × I => dg l.2) L (fun m w => C m w o) τ
        (fun l => ((-1 : ℤ) ^ ((l.1 : ℕ) + 1)) • ∑ x ∈ Finset.range N ×ˢ Finset.univ,
          p (l.1 + 2 + x.1) l.2 x.2 * E x) := by
    refine wordSeriesInsert_congr _ _ _ _ _ fun l => ?_
    by_cases hl : B ≤ (l.1 : ℕ) + 1
    · exact Or.inr fun m w => hCB _ _ _ 0 (by simpa using hl)
    left
    obtain ⟨⟨k, hk⟩, a⟩ := l
    simp only at hl
    have hAs : wordSeries (fun l : Fin B × I => dg l.2) L (fun m w => A m w (⟨k, hk⟩, a)) τ =
        ((-1 : ℤ) ^ (k + 1)) • ∑ x ∈ Finset.range N ×ˢ Finset.univ, p (k + 2 + x.1) a x.2 *
          wordSeries (fun l : Fin B × I => dg l.2) L (fun m w => C m w x) τ := by
      simp only [hA]
      rw [wordSeries_sum_mul L (Finset.range N ×ˢ Finset.univ)
        (fun x : ℕ × I => ((-1 : ℤ) ^ (k + 1)) • p (k + 2 + x.1) a x.2)
        (fun x s => hzc _ _ _ (hpc _ _ _ _)) (fun x m w => C m w x) τ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => smul_mul_assoc _ _ _
    have hMs : ∑ b, M (⟨k, hk⟩, a) b * τ b = ((-1 : ℤ) ^ k) • ∑ k' ∈ Finset.range (k + 2), ∑ b,
        p (k + 1 - k') a b * (K (k' : ℤ) b - if k' = 1 then e b else 0) := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ i : Fin B, ∑ b, M (⟨k, hk⟩, a) (i, b) * τ (i, b) =
          (fun k' : ℕ => if k' ≤ k + 1 then ((-1 : ℤ) ^ k) • ∑ b,
            p (k + 1 - k') a b * (K (k' : ℤ) b - if k' = 1 then e b else 0) else 0) i := by
        intro i
        by_cases hi : (i : ℕ) ≤ k + 1
        · simp only [hM, hτ, hi, ↓reduceIte]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_mul_smul_comm, pow_add, mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, mul_one]
        · simp only [hM, hi, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun k' : ℕ =>
        if k' ≤ k + 1 then ((-1 : ℤ) ^ k) • ∑ b,
            p (k + 1 - k') a b * (K (k' : ℤ) b - if k' = 1 then e b else 0) else 0) B,
        ← Finset.sum_filter, Finset.smul_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k'
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hDs : D (τ (⟨k, hk⟩, a)) = -(((-1 : ℤ) ^ k) • (∑ k' ∈ Finset.range (k + 2), ∑ b,
          p (k + 1 - k') a b * (K (k' : ℤ) b - if k' = 1 then e b else 0) +
        ∑ b, p k a b * e b + ∑ x ∈ Finset.range N ×ˢ Finset.univ,
          p (k + 2 + x.1) a x.2 * K (-(x.1 : ℤ) - 1) x.2)) := by
      have h1 : D (if k = 1 then e a else 0) = 0 := by
        split_ifs
        · exact heD a
        · exact map_zero _
      rw [hτ, map_zsmul, map_sub]
      simp only
      rw [h1, sub_zero, hDK, smul_neg, sum_range_split_modes N k _ fun j hj =>
        Finset.sum_eq_zero fun b _ => by rw [hpN j a b hj, zero_mul], Finset.sum_product]
      congr 2
      have h2 : ∑ b, p k a b * e b = ∑ k' ∈ Finset.range (k + 2), ∑ b,
          p (k + 1 - k') a b * (if k' = 1 then e b else 0) := by
        symm
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k' _ h
          simp [h]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      congr 1
      · rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k' hk' => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_add, sub_add_cancel]
        have h3 := Finset.mem_range.mp hk'
        rw [show (k : ℤ) + 1 - ((k + 1 - k' : ℕ) : ℤ) = k' by omega]
      · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => ?_
        rw [show (k : ℤ) + 1 - ((k + 2 + q : ℕ) : ℤ) = -(q : ℤ) - 1 by omega]
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [hAs, hMs, hDs, hv₀]
    simp only [hE, mul_sub, Finset.sum_sub_distrib, pow_succ]
    module
  -- the negative modes of the solution
  have hK' : D (K (-(o.1 : ℤ) - 1) o.2) =
      (∑ i ∈ Finset.range (N + 1) ×ˢ Finset.univ,
        R i o * K (-((o.1 + i.1 - 1 : ℕ) : ℤ) - 1) i.2) + ∑ l, τ l * U l o := by
    have hUs : ∑ l, τ l * U l o = if o.1 = 0 then -∑ b, p 0 o.2 b * K 0 b else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, hB⟩ : Fin B)]
      · by_cases h0 : o.1 = 0
        · rw [ite_eq_left h0, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hU, hτ]
          simp [h0, hpc]
        · simp [hU, h0]
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [hU, this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hRs : (∑ i ∈ Finset.range (N + 1) ×ˢ Finset.univ,
        R i o * K (-((o.1 + i.1 - 1 : ℕ) : ℤ) - 1) i.2) = ∑ j ∈ Finset.range (N + 1),
          if o.1 = 0 ∧ j = 0 then 0 else
            -∑ b, p j o.2 b * K (-(o.1 : ℤ) - 1 + 1 - (j : ℤ)) b := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hR]
      split_ifs with h
      · simp
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [neg_mul, show -((o.1 + j - 1 : ℕ) : ℤ) - 1 = -(o.1 : ℤ) - 1 + 1 - (j : ℤ) by omega]
    rw [hDK, hUs, hRs]
    by_cases h0 : o.1 = 0
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [h0, true_and, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true,
        Finset.sum_neg_distrib, add_zero, neg_add]
      simp
    · simp [h0, Finset.sum_neg_distrib]
  rw [hE, map_sub, hN, hK', hins]
  simp only [hE, mul_sub, Finset.sum_sub_distrib]
  abel

end Difference

end HodgeAtoms.QRR
