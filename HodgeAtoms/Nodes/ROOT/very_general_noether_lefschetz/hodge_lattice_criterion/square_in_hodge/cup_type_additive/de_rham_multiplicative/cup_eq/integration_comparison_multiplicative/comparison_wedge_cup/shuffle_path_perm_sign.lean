module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- The sign of a shuffle permutation attached to a lattice path: for `σ` a permutation of
`Fin (p + q)` whose inverse is strictly monotone on each block and which satisfies the
threshold formulas for the path `x`, the sign of `σ`, as an integer, is `(-1)` raised to the
sum of the second coordinates of `x` plus `q * (q + 1) / 2`. -/
@[blueprint "HodgeAtoms.shufflePath_perm_sign"]
theorem shufflePath_perm_sign {p q : ℕ}
    (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val})
    (σ : Equiv.Perm (Fin (p + q)))
    (hσA : StrictMono (σ.symm ∘ Fin.castAdd q))
    (hσB : StrictMono (σ.symm ∘ Fin.natAdd p))
    (hthresh : ∀ i : Fin (p + q + 1),
      (∀ j : Fin p, ((σ.symm (Fin.castAdd q j)).val < i.val ↔
        j.val < (x.val.1 i).val)) ∧
      (∀ j : Fin q, ((σ.symm (Fin.natAdd p j)).val < i.val ↔
        j.val < (x.val.2 i).val))) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = (-1 : ℤ) ^ ((∑ i, (x.val.2 i).val) + q * (q + 1) / 2) := by
  -- The number of elements of `Fin m` with value `< k` is `k`, for `k ≤ m`.
  have hcardlt : ∀ {m k : ℕ}, k ≤ m →
      (Finset.univ.filter fun t : Fin m => t.val < k).card = k := by
    intro m k hk
    have e : {t : Fin m // t.val < k} ≃ Fin k :=
      ⟨fun t => ⟨t.val, t.property⟩,
       fun s => ⟨⟨s.val, s.isLt.trans_le hk⟩, s.isLt⟩,
       fun t => Subtype.ext (Fin.ext rfl),
       fun s => Fin.ext rfl⟩
    have h := Fintype.card_congr e
    rw [Fintype.card_fin] at h
    rw [← Fintype.card_subtype]
    exact h
  -- Strict monotonicity of the block position maps, in values.
  have hposA_lt : ∀ {a b : Fin p},
      (σ.symm (Fin.castAdd q a)).val < (σ.symm (Fin.castAdd q b)).val ↔ a.val < b.val :=
    fun {a b} => hσA.lt_iff_lt
  have hposB_lt : ∀ {a b : Fin q},
      (σ.symm (Fin.natAdd p a)).val < (σ.symm (Fin.natAdd p b)).val ↔ a.val < b.val :=
    fun {a b} => hσB.lt_iff_lt
  -- Every value of `σ` lies in the first block or in the second block.
  have hdecomp : ∀ t : Fin (p + q),
      (∃ k : Fin p, σ t = Fin.castAdd q k) ∨ (∃ l : Fin q, σ t = Fin.natAdd p l) := by
    intro t
    by_cases h : (σ t).val < p
    · left
      exact ⟨⟨(σ t).val, h⟩, Fin.ext (by simp)⟩
    · right
      refine ⟨⟨(σ t).val - p, by have hlt := (σ t).isLt; omega⟩, Fin.ext ?_⟩
      simp only [Fin.val_natAdd]
      omega
  -- The second coordinate before a vertical step is the index of that step.
  have hBstep : ∀ l : Fin q,
      (x.val.2 (σ.symm (Fin.natAdd p l)).castSucc).val = l.val := by
    intro l
    have hiff : ∀ l' : Fin q,
        l'.val < (x.val.2 (σ.symm (Fin.natAdd p l)).castSucc).val ↔ l'.val < l.val := by
      intro l'
      have hth := (hthresh (σ.symm (Fin.natAdd p l)).castSucc).2 l'
      rw [Fin.val_castSucc] at hth
      exact hth.symm.trans hposB_lt
    rcases lt_trichotomy (x.val.2 (σ.symm (Fin.natAdd p l)).castSucc).val l.val with
      h | h | h
    · exfalso
      have hlt := l.isLt
      have hcon := (hiff ⟨(x.val.2 (σ.symm (Fin.natAdd p l)).castSucc).val, by omega⟩).mpr h
      exact lt_irrefl _ hcon
    · exact h
    · exfalso
      have hcon := (hiff l).mp h
      exact lt_irrefl _ hcon
  -- Split the sum of second coordinates over steps by the two blocks of `σ.symm`.
  have hsum_steps : (∑ j : Fin (p + q), (x.val.2 j.castSucc).val) =
      (∑ k : Fin p, (x.val.2 (σ.symm (Fin.castAdd q k)).castSucc).val) +
        (∑ l : Fin q, l.val) := by
    have h1 : (∑ j : Fin (p + q), (x.val.2 j.castSucc).val) =
        ∑ t : Fin (p + q), (x.val.2 (σ.symm t).castSucc).val :=
      (Equiv.sum_comp σ.symm (fun j => (x.val.2 j.castSucc).val)).symm
    rw [h1, Fin.sum_univ_add]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact hBstep l
  -- The last vertex has second coordinate `q`.
  have hlast : (x.val.2 (Fin.last (p + q))).val = q := by
    have hx := x.property (Fin.last (p + q))
    rw [Fin.val_last] at hx
    have h1 : (x.val.1 (Fin.last (p + q))).val ≤ p :=
      Nat.le_of_lt_succ (x.val.1 (Fin.last (p + q))).isLt
    have h2 : (x.val.2 (Fin.last (p + q))).val ≤ q :=
      Nat.le_of_lt_succ (x.val.2 (Fin.last (p + q))).isLt
    omega
  have hBsum : (∑ i : Fin (p + q + 1), (x.val.2 i).val) =
      (∑ k : Fin p, (x.val.2 (σ.symm (Fin.castAdd q k)).castSucc).val) +
        (∑ l : Fin q, l.val) + q := by
    rw [Fin.sum_univ_castSucc (fun i => (x.val.2 i).val), hsum_steps, hlast]
  -- The sum of the values of `Fin (q + 1)` is the triangular number.
  have hTri : (∑ l : Fin q, l.val) + q = q * (q + 1) / 2 := by
    have hsumfin : (∑ i : Fin (q + 1), i.val) = q * (q + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i) (q + 1), Finset.sum_range_id]
      congr 1
      rw [Nat.add_sub_cancel, Nat.mul_comm]
    have hsplit := Fin.sum_univ_castSucc (fun i : Fin (q + 1) => i.val)
    rw [hsumfin] at hsplit
    simp only [Fin.val_castSucc, Fin.val_last] at hsplit
    exact hsplit.symm
  -- The goal exponent exceeds the horizontal-step sum by twice the triangular number.
  have hExp : (∑ i, (x.val.2 i).val) + q * (q + 1) / 2 =
      (∑ k : Fin p, (x.val.2 (σ.symm (Fin.castAdd q k)).castSucc).val) +
        2 * (q * (q + 1) / 2) := by
    rw [hBsum]
    have h := hTri
    omega
  -- The inner inversion product at each step `j`.
  have hinner : ∀ j : Fin (p + q),
      (∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤˣ) else -1)) =
        (-1 : ℤˣ) ^ (if (σ j).val < p then (x.val.2 j.castSucc).val else 0) := by
    intro j
    have hprod : (∏ i ∈ Finset.Iio j, (if σ i < σ j then (1 : ℤˣ) else -1)) =
        (-1 : ℤˣ) ^ ((Finset.Iio j).filter (fun i => σ j < σ i)).card := by
      have hfac : ∀ i ∈ Finset.Iio j,
          (if σ i < σ j then (1 : ℤˣ) else -1) =
            (if σ j < σ i then (-1 : ℤˣ) else 1) := by
        intro i hi
        rw [Finset.mem_Iio] at hi
        have hne : σ i ≠ σ j :=
          fun h => (ne_of_lt hi) (Equiv.injective σ h)
        by_cases h1 : σ i < σ j
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => lt_asymm h1 h2)]
        · rw [ite_eq_right h1, ite_eq_left]
          rcases lt_trichotomy (σ i) (σ j) with h | h | h
          · exact absurd h h1
          · exact absurd h hne
          · exact h
      rw [Finset.prod_congr rfl hfac, Finset.prod_ite]
      simp [Finset.prod_const]
    by_cases hhor : (σ j).val < p
    · rw [hprod, ite_eq_left hhor]
      congr 1
      obtain ⟨k, hk⟩ : ∃ k : Fin p, σ j = Fin.castAdd q k :=
        ⟨⟨(σ j).val, hhor⟩, Fin.ext (by simp)⟩
      have hposj : σ.symm (Fin.castAdd q k) = j := by
        rw [← hk]
        exact Equiv.symm_apply_apply σ j
      have hinjB : Function.Injective (fun l : Fin q => σ.symm (Fin.natAdd p l)) := by
        intro a b hab
        have h1 : Fin.natAdd p a = Fin.natAdd p b := Equiv.injective σ.symm hab
        apply Fin.ext
        have hv := congrArg Fin.val h1
        simp only [Fin.val_natAdd] at hv
        omega
      have hset : (Finset.Iio j).filter (fun i => σ j < σ i) =
          (Finset.univ.filter fun l : Fin q =>
            (σ.symm (Fin.natAdd p l)).val < j.val).image
            (fun l => σ.symm (Fin.natAdd p l)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hij, hσlt⟩
          rcases hdecomp i with ⟨k', hk'⟩ | ⟨l, hl⟩
          · exfalso
            have hposi : σ.symm (Fin.castAdd q k') = i := by
              rw [← hk']
              exact Equiv.symm_apply_apply σ i
            have hkk : k.val < k'.val := by
              rw [hk, hk'] at hσlt
              exact hσlt
            have hji : j < i := by
              rw [← hposj, ← hposi]
              exact hposA_lt.mpr hkk
            exact lt_asymm hij hji
          · have hposi : σ.symm (Fin.natAdd p l) = i := by
              rw [← hl]
              exact Equiv.symm_apply_apply σ i
            refine ⟨l, ?_, hposi⟩
            rw [hposi]
            exact hij
        · rintro ⟨l, hl, rfl⟩
          constructor
          · exact hl
          · rw [Equiv.apply_symm_apply]
            have hv : (σ j).val < (Fin.natAdd p l).val := by
              simp only [Fin.val_natAdd]
              omega
            exact hv
      rw [hset, Finset.card_image_of_injective _ hinjB]
      have hfiltereq : (Finset.univ.filter fun l : Fin q =>
            (σ.symm (Fin.natAdd p l)).val < j.val) =
          Finset.univ.filter fun l : Fin q =>
            l.val < (x.val.2 j.castSucc).val := by
        apply Finset.filter_congr
        intro l _
        have hth := (hthresh j.castSucc).2 l
        rw [Fin.val_castSucc] at hth
        exact hth
      rw [hfiltereq]
      exact hcardlt (Nat.le_of_lt_succ (x.val.2 j.castSucc).isLt)
    · rw [hprod, ite_eq_right hhor]
      obtain ⟨lj, hlj⟩ : ∃ l : Fin q, σ j = Fin.natAdd p l := by
        rcases hdecomp j with ⟨k, hk⟩ | ⟨l, hl⟩
        · exfalso
          apply hhor
          rw [hk]
          simp
        · exact ⟨l, hl⟩
      have hposj : σ.symm (Fin.natAdd p lj) = j := by
        rw [← hlj]
        exact Equiv.symm_apply_apply σ j
      have hempty : (Finset.Iio j).filter (fun i => σ j < σ i) = ∅ := by
        apply Finset.filter_false_of_mem
        intro i hi
        rw [Finset.mem_Iio] at hi
        have hlt : σ i < σ j := by
          rcases hdecomp i with ⟨k, hk⟩ | ⟨l, hl⟩
          · have hposi : σ.symm (Fin.castAdd q k) = i := by
              rw [← hk]
              exact Equiv.symm_apply_apply σ i
            have hv : (σ i).val < (σ j).val := by
              rw [hk, hlj]
              simp only [Fin.val_castAdd, Fin.val_natAdd]
              have := k.isLt
              omega
            exact hv
          · have hposi : σ.symm (Fin.natAdd p l) = i := by
              rw [← hl]
              exact Equiv.symm_apply_apply σ i
            have hll : l.val < lj.val := by
              have hvv : (σ.symm (Fin.natAdd p l)).val <
                  (σ.symm (Fin.natAdd p lj)).val := by
                rw [hposi, hposj]
                exact hi
              exact hposB_lt.mp hvv
            have hv : (σ i).val < (σ j).val := by
              rw [hl, hlj]
              simp only [Fin.val_natAdd]
              omega
            exact hv
        exact fun hgt => lt_asymm hlt hgt
      rw [hempty]
      simp
  -- Assemble the sign as a power of `-1`.
  have hsign : Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (∑ k : Fin p, (x.val.2 (σ.symm (Fin.castAdd q k)).castSucc).val) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio σ]
    have step1 : (∏ j : Fin (p + q), ∏ i ∈ Finset.Iio j,
          (if σ i < σ j then (1 : ℤˣ) else -1)) =
        ∏ j : Fin (p + q), (-1 : ℤˣ) ^
          (if (σ j).val < p then (x.val.2 j.castSucc).val else 0) :=
      Finset.prod_congr rfl fun j _ => hinner j
    rw [step1, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hG1 : (∑ j : Fin (p + q),
          (if (σ j).val < p then (x.val.2 j.castSucc).val else 0)) =
        ∑ j : Fin (p + q),
          (if (σ j).val < p then (x.val.2 (σ.symm (σ j)).castSucc).val else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Equiv.symm_apply_apply]
    have hG2 : (∑ j : Fin (p + q),
          (if (σ j).val < p then (x.val.2 (σ.symm (σ j)).castSucc).val else 0)) =
        ∑ t : Fin (p + q),
          (if t.val < p then (x.val.2 (σ.symm t).castSucc).val else 0) :=
      Equiv.sum_comp σ
        (fun t => if t.val < p then (x.val.2 (σ.symm t).castSucc).val else 0)
    rw [hG1, hG2, Fin.sum_univ_add]
    have hzero : (∑ l : Fin q,
          (if (Fin.natAdd p l).val < p then
            (x.val.2 (σ.symm (Fin.natAdd p l)).castSucc).val else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rw [ite_eq_right]
      simp only [Fin.val_natAdd]
      omega
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ite_eq_left]
    simp only [Fin.val_castAdd]
    exact k.isLt
  have hcast : (((-1 : ℤˣ) ^
        (∑ k : Fin p, (x.val.2 (σ.symm (Fin.castAdd q k)).castSucc).val) : ℤˣ) : ℤ) =
      (-1 : ℤ) ^
        (∑ k : Fin p, (x.val.2 (σ.symm (Fin.castAdd q k)).castSucc).val) := by
    simp
  rw [hsign, hcast, hExp, pow_add, pow_mul]
  simp

end HodgeAtoms
