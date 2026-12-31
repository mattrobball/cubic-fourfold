module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public section

namespace HodgeAtoms

/-- If two sequences in a complex vector space each satisfy a backward linear recurrence with
positive integer lags and agree below some integer, then they agree everywhere. -/
theorem bigJFixed_jump_unique {M : Type} [AddCommGroup M] [Module ℂ M]
    (u v : ℤ → M)
    (hu : ∃ (s : Finset ℕ) (c : ℕ → ℂ),
      ∀ k : ℤ, u k = ∑ j ∈ s, c j • u (k - ((j : ℤ) + 1)))
    (hv : ∃ (s : Finset ℕ) (c : ℕ → ℂ),
      ∀ k : ℤ, v k = ∑ j ∈ s, c j • v (k - ((j : ℤ) + 1)))
    (h : ∃ L : ℤ, ∀ k < L, u k = v k) :
    u = v := by
  obtain ⟨s, c, hu⟩ := hu
  obtain ⟨t, d, hv⟩ := hv
  obtain ⟨L, hL⟩ := h
  let w : ℤ → M := fun k => u k - v k
  have hw_apply : ∀ k : ℤ, w k = u k - v k := by
    intro k
    rfl
  have hw0 : ∀ k < L, w k = 0 := by
    intro k hk
    rw [hw_apply k]
    exact sub_eq_zero.mpr (hL k hk)
  have vanish : ∀ (x : ℤ → M) (S : Finset ℕ) (a : ℕ → ℂ),
      (∀ k < L, x k = 0) →
      (∀ k : ℤ, x k = ∑ j ∈ S, a j • x (k - ((j : ℤ) + 1))) →
      ∀ k : ℤ, x k = 0 := by
    intro x S a hx0 hxrec
    have hmain : ∀ n : ℕ, ∀ k : ℤ, k - L = (n : ℤ) → x k = 0 := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih k hk
      by_cases hlt : k < L
      · exact hx0 k hlt
      · rw [hxrec k]
        apply Finset.sum_eq_zero
        intro j hj
        have hpred_lt : k - ((j : ℤ) + 1) < k := by
          have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
          omega
        by_cases hjlt : k - ((j : ℤ) + 1) < L
        · rw [hx0 _ hjlt, smul_zero]
        · have hge : L ≤ k - ((j : ℤ) + 1) := le_of_not_gt hjlt
          have hnonneg : 0 ≤ k - ((j : ℤ) + 1) - L := by omega
          let m : ℕ := (k - ((j : ℤ) + 1) - L).toNat
          have hm_eq : k - ((j : ℤ) + 1) - L = (m : ℤ) := by
            change k - ((j : ℤ) + 1) - L =
              (((k - ((j : ℤ) + 1) - L).toNat) : ℤ)
            exact (Int.toNat_of_nonneg hnonneg).symm
          have hm_lt : m < n := by
            have h1 : (m : ℤ) < (n : ℤ) := by
              rw [← hm_eq, ← hk]
              omega
            exact Int.ofNat_lt.mp h1
          rw [ih m hm_lt (k - ((j : ℤ) + 1)) hm_eq, smul_zero]
    intro k
    by_cases hlt : k < L
    · exact hx0 k hlt
    · have hnonneg : 0 ≤ k - L := by omega
      have hk : k - L = (((k - L).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
      exact hmain (k - L).toNat k hk
  let z : ℤ → M := fun k => w k - ∑ j ∈ s, c j • w (k - ((j : ℤ) + 1))
  have hz_apply : ∀ k : ℤ, z k = w k - ∑ j ∈ s, c j • w (k - ((j : ℤ) + 1)) := by
    intro k
    rfl
  have hz0 : ∀ k < L, z k = 0 := by
    intro k hk
    rw [hz_apply k]
    have hwk : w k = 0 := hw0 k hk
    have hsum : ∑ j ∈ s, c j • w (k - ((j : ℤ) + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
      have hlt : k - ((j : ℤ) + 1) < L := by omega
      rw [hw0 _ hlt, smul_zero]
    rw [hwk, hsum, sub_zero]
  have hz_eq : ∀ k : ℤ, z k = - v k + ∑ j ∈ s, c j • v (k - ((j : ℤ) + 1)) := by
    intro k
    have hz_as_res : z k =
        (u k - ∑ j ∈ s, c j • u (k - ((j : ℤ) + 1))) -
        (v k - ∑ j ∈ s, c j • v (k - ((j : ℤ) + 1))) := by
      rw [hz_apply k]
      simp only [hw_apply, smul_sub, Finset.sum_sub_distrib]
      rw [sub_sub_sub_comm]
    rw [hz_as_res, sub_eq_zero.mpr (hu k), zero_sub, neg_sub, sub_eq_neg_add]
  have hz_rec : ∀ k : ℤ, z k = ∑ i ∈ t, d i • z (k - ((i : ℤ) + 1)) := by
    intro k
    have hR : ∑ i ∈ t, d i • z (k - ((i : ℤ) + 1))
        = - v k + ∑ j ∈ s, c j • v (k - ((j : ℤ) + 1)) := by
      have h1 : ∑ i ∈ t, d i • z (k - ((i : ℤ) + 1))
          = ∑ i ∈ t, d i • (- v (k - ((i : ℤ) + 1)) +
              ∑ j ∈ s, c j • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hz_eq (k - ((i : ℤ) + 1))]
        apply congrArg (fun x => d i • x)
        apply congrArg (fun x => - v (k - ((i : ℤ) + 1)) + x)
        apply Finset.sum_congr rfl
        intro j hj
        rw [show (k - ((i : ℤ) + 1)) - ((j : ℤ) + 1) =
            (k - ((j : ℤ) + 1)) - ((i : ℤ) + 1) by
          simpa using sub_sub_sub_comm k ((i : ℤ) + 1) ((j : ℤ) + 1) 0]
      have h2 : ∑ i ∈ t, d i • (- v (k - ((i : ℤ) + 1)) +
              ∑ j ∈ s, c j • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1)))
          = - ∑ i ∈ t, d i • v (k - ((i : ℤ) + 1)) +
              ∑ i ∈ t, ∑ j ∈ s,
                (d i) • ((c j) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1))) := by
        simp only [smul_add, smul_neg, Finset.smul_sum, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
      have h3 : ∑ i ∈ t, ∑ j ∈ s,
            (d i) • ((c j) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1)))
          = ∑ j ∈ s, c j • v (k - ((j : ℤ) + 1)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        have hswap : ∑ i ∈ t,
              (d i) • ((c j) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1)))
            = ∑ i ∈ t,
              (c j) • ((d i) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1))) := by
          apply Finset.sum_congr rfl
          intro i hi
          calc
            (d i) • ((c j) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1)))
                = ((d i) * (c j)) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1)) :=
                    smul_smul (d i) (c j) _
            _ = ((c j) * (d i)) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1)) := by
                    rw [mul_comm]
            _ = (c j) • ((d i) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1))) :=
                    (smul_smul (c j) (d i) _).symm
        rw [hswap, ← Finset.smul_sum]
        rw [← hv (k - ((j : ℤ) + 1))]
      calc
        ∑ i ∈ t, d i • z (k - ((i : ℤ) + 1))
            = - ∑ i ∈ t, d i • v (k - ((i : ℤ) + 1)) +
                ∑ i ∈ t, ∑ j ∈ s,
                  (d i) • ((c j) • v ((k - ((j : ℤ) + 1)) - ((i : ℤ) + 1))) := by
              rw [h1, h2]
        _ = - v k + ∑ j ∈ s, c j • v (k - ((j : ℤ) + 1)) := by
              rw [h3, ← hv k]
    exact (hz_eq k).trans hR.symm
  have hz_zero : ∀ k : ℤ, z k = 0 := vanish z t d hz0 hz_rec
  have hw_rec : ∀ k : ℤ, w k = ∑ j ∈ s, c j • w (k - ((j : ℤ) + 1)) := by
    intro k
    have hz := hz_zero k
    rw [hz_apply k] at hz
    exact sub_eq_zero.mp hz
  have hw_zero : ∀ k : ℤ, w k = 0 := vanish w s c hw0 hw_rec
  funext k
  have hwk := hw_zero k
  rw [hw_apply k] at hwk
  exact sub_eq_zero.mp hwk

end HodgeAtoms
