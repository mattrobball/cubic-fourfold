module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.GroupTheory.Finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.weight_monoid
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Pi

public section

namespace HodgeAtoms

/-- Facet data for a saturated finitely generated submonoid of `ℤ ^ n` spanning the
ambient lattice: there are finitely many primitive integral linear forms cutting out
the monoid, each form has a point of the monoid on its hyperplane that is strictly
positive for every other form, and each form takes the value `1` somewhere. -/
theorem exists_facet_data {n : ℕ} (S : AddSubmonoid (Fin n → ℤ)) (hfg : S.FG)
    (hsat : ∀ x (k : ℕ), 0 < k → k • x ∈ S → x ∈ S)
    (hgen : ∀ x, ∃ a ∈ S, ∃ b ∈ S, x = a - b) :
    ∃ (m : ℕ) (l : Fin m → (Fin n → ℤ) →+ ℤ) (sf xx : Fin m → Fin n → ℤ),
      (∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x) ∧ (∀ j, sf j ∈ S) ∧ (∀ j, l j (sf j) = 0) ∧
      (∀ j k, k ≠ j → 0 < l k (sf j)) ∧ (∀ j, l j (xx j) = 1) := by
  classical
  haveI : IsBezout ℤ := IsBezout.of_isPrincipalIdealRing ℤ
  obtain ⟨Lvec, hLvec⟩ := exists_finset_mem_nsmulSaturation_iff (n := Fin n) hfg
  have hSeq : ∀ x, x ∈ S ↔ ∀ v ∈ Lvec, 0 ≤ ∑ i, v i * x i := by
    intro x
    rw [← hLvec x]
    constructor
    · intro hx
      exact AddSubmonoid.mem_nsmulSaturation.mpr ⟨1, one_pos, by simpa using hx⟩
    · intro hx
      obtain ⟨k, hkpos, hk⟩ := AddSubmonoid.mem_nsmulSaturation.mp hx
      exact hsat x k hkpos hk
  -- The gcd of the coefficients of a vector, and its primitivization.
  let gcdv : (Fin n → ℤ) → ℤ := fun v => Finset.gcd Finset.univ v
  let primVec : (Fin n → ℤ) → (Fin n → ℤ) := fun v i => v i / gcdv v
  have hgcdv_dvd : ∀ (v : Fin n → ℤ) (i : Fin n), gcdv v ∣ v i := by
    intro v i
    exact Finset.gcd_dvd (Finset.mem_univ i)
  have hgcdv_nonneg : ∀ v : Fin n → ℤ, 0 ≤ gcdv v := by
    intro v
    exact Finset.Int.finsetGcd_nonneg
  have hgcdv_pos : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < gcdv v := by
    intro v hv
    rcases lt_or_eq_of_le (hgcdv_nonneg v) with h | h
    · exact h
    · exfalso
      apply hv
      funext i
      have h0 : gcdv v = 0 := h.symm
      have hd := hgcdv_dvd v i
      rw [h0] at hd
      simpa using hd
  have hprimVec_zero : primVec 0 = 0 := by
    funext i
    simp [primVec]
  have hprimVec_ne : ∀ v : Fin n → ℤ, v ≠ 0 → primVec v ≠ 0 := by
    intro v hv hzero
    apply hv
    funext i
    have hi : primVec v i = 0 := by rw [hzero]; rfl
    have h := Int.mul_ediv_cancel' (hgcdv_dvd v i)
    have hi2 : v i / gcdv v = 0 := hi
    rw [hi2, mul_zero] at h
    exact h.symm
  have hident : ∀ (v : Fin n → ℤ) (x : Fin n → ℤ),
      ∑ i, v i * x i = gcdv v * ∑ i, primVec v i * x i := by
    intro v x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    show v i * x i = gcdv v * (primVec v i * x i)
    rw [show primVec v i = v i / gcdv v from rfl, ← mul_assoc,
      Int.mul_ediv_cancel' (hgcdv_dvd v i)]
  have hprim_gcd : ∀ v : Fin n → ℤ, v ≠ 0 → gcdv (primVec v) = 1 := by
    intro v hv
    obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul Finset.univ v
    have hdpos := hgcdv_pos v hv
    have hdne : gcdv v ≠ 0 := ne_of_gt hdpos
    have hsum1 : ∑ i, primVec v i * g i = 1 := by
      apply mul_left_cancel₀ hdne (a := gcdv v)
      rw [mul_one]
      calc gcdv v * ∑ i, primVec v i * g i = ∑ i, v i * g i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            show gcdv v * (primVec v i * g i) = v i * g i
            rw [show primVec v i = v i / gcdv v from rfl, ← mul_assoc,
              Int.mul_ediv_cancel' (hgcdv_dvd v i)]
        _ = gcdv v := hg.symm
    have hdvd1 : gcdv (primVec v) ∣ 1 := by
      rw [← hsum1]
      exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (hgcdv_dvd _ i) _
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with h | h
    · exact h
    · have hnn := hgcdv_nonneg (primVec v)
      omega
  -- Primitivized forms still cut out S.
  let L1 : Finset (Fin n → ℤ) := (Lvec.image primVec).erase 0
  have hcutL1 : ∀ x, x ∈ S ↔ ∀ v ∈ L1, 0 ≤ ∑ i, v i * x i := by
    intro x
    constructor
    · intro hx v hv
      obtain ⟨l, hlL, hl_eq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hv).2
      have hsum_l := (hSeq x).mp hx l hlL
      by_cases hl0 : l = 0
      · subst hl0
        rw [← hl_eq, hprimVec_zero]
        simp
      · have hdpos := hgcdv_pos l hl0
        have h1 : ∑ i, l i * x i = gcdv l * ∑ i, primVec l i * x i := hident l x
        rw [← hl_eq]
        by_contra hneg
        push_neg at hneg
        have hlt := mul_neg_of_pos_of_neg hdpos hneg
        linarith
    · intro hx
      apply (hSeq x).mpr
      intro l hlL
      by_cases hl0 : l = 0
      · subst hl0
        simp
      · have hmem : primVec l ∈ L1 :=
          Finset.mem_erase.mpr ⟨hprimVec_ne l hl0, Finset.mem_image.mpr ⟨l, hlL, rfl⟩⟩
        have h1 := hx _ hmem
        rw [hident l x]
        exact mul_nonneg (hgcdv_pos l hl0).le h1
  -- Choose a cardinality-minimal subcollection still cutting out S.
  have hex : ∃ m, ∃ L : Finset (Fin n → ℤ),
      (L ⊆ L1 ∧ ∀ x, x ∈ S ↔ ∀ v ∈ L, 0 ≤ ∑ i, v i * x i) ∧ L.card = m :=
    ⟨L1.card, L1, ⟨Finset.Subset.refl _, hcutL1⟩, rfl⟩
  obtain ⟨L, hLprop, hLcard⟩ := Nat.find_spec hex
  obtain ⟨hLsub, hLcut⟩ := hLprop
  have hLmin : ∀ L' : Finset (Fin n → ℤ),
      (L' ⊆ L1 ∧ ∀ x, x ∈ S ↔ ∀ v ∈ L', 0 ≤ ∑ i, v i * x i) → L.card ≤ L'.card := by
    intro L' hL'
    rw [hLcard]
    exact Nat.find_min' hex ⟨L', hL', rfl⟩
  have hL0 : ∀ v ∈ L, v ≠ 0 := by
    intro v hv hv0
    have hv1 : v ∈ L1 := hLsub hv
    rw [hv0] at hv1
    exact (Finset.mem_erase.mp hv1).1 rfl
  have hLprim : ∀ v ∈ L, gcdv v = 1 := by
    intro v hv
    have hv1 : v ∈ L1 := hLsub hv
    obtain ⟨l, hlL, hl_eq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hv1).2
    have hl0 : l ≠ 0 := by
      intro h0
      apply hL0 v hv
      rw [← hl_eq, h0, hprimVec_zero]
    rw [← hl_eq]
    exact hprim_gcd l hl0
  -- Irredundancy: dropping any one form enlarges the cut-out set.
  have hirr : ∀ v ∈ L, ∃ x : Fin n → ℤ, (∀ w ∈ L, w ≠ v → 0 ≤ ∑ i, w i * x i) ∧
      ∑ i, v i * x i < 0 := by
    intro v hv
    by_contra hcon
    push_neg at hcon
    have hP : L.erase v ⊆ L1 ∧ ∀ x, x ∈ S ↔ ∀ w ∈ L.erase v, 0 ≤ ∑ i, w i * x i := by
      refine ⟨(Finset.erase_subset v L).trans hLsub, fun x => ⟨?_, ?_⟩⟩
      · intro hx w hw
        exact (hLcut x).mp hx w (Finset.mem_of_mem_erase hw)
      · intro hx
        apply (hLcut x).mpr
        intro w hw
        by_cases hwv : w = v
        · subst hwv
          exact hcon x fun w' hw' hne =>
            hx w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)
        · exact hx w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    have hle := hLmin _ hP
    rw [Finset.card_erase_of_mem hv] at hle
    have hpos : 0 < L.card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  -- Enumerate L by Fin m.
  let m : ℕ := L.card
  let e : Fin m ≃ L := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let vv : Fin m → (Fin n → ℤ) := fun j => (e j).1
  have hvv_mem : ∀ j, vv j ∈ L := fun j => (e j).2
  have hvv_inj : Function.Injective vv := by
    intro a b hab
    apply e.injective
    exact Subtype.ext hab
  have hvv_ne : ∀ j, vv j ≠ 0 := fun j => hL0 _ (hvv_mem j)
  -- An interior point of S, strictly positive for every form.
  have ht_exists : ∀ j, ∃ t ∈ S, 0 < ∑ i, vv j i * t i := by
    intro j
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hvv_ne j)
    simp only [Pi.zero_apply] at hi
    let x : Fin n → ℤ := Pi.single i 1
    have hsumx : ∑ k, vv j k * x k = vv j i := by
      rw [Finset.sum_eq_single i]
      · simp [x]
      · intro k _ hk
        simp [x, Pi.single_apply, hk]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    obtain ⟨a, haS, b, hbS, hxab⟩ := hgen x
    have ha_nonneg : 0 ≤ ∑ k, vv j k * a k := (hLcut a).mp haS _ (hvv_mem j)
    have hb_nonneg : 0 ≤ ∑ k, vv j k * b k := (hLcut b).mp hbS _ (hvv_mem j)
    have hdiff : ∑ k, vv j k * x k =
        (∑ k, vv j k * a k) - (∑ k, vv j k * b k) := by
      rw [hxab]
      simp [mul_sub, Finset.sum_sub_distrib]
    have hne : (∑ k, vv j k * a k) - (∑ k, vv j k * b k) ≠ 0 := by
      rw [← hdiff, hsumx]
      exact hi
    by_cases ha0 : 0 < ∑ k, vv j k * a k
    · exact ⟨a, haS, ha0⟩
    · refine ⟨b, hbS, ?_⟩
      have haeq : ∑ k, vv j k * a k = 0 :=
        le_antisymm (le_of_not_gt ha0) ha_nonneg
      rcases lt_or_eq_of_le hb_nonneg with h | h
      · exact h
      · exfalso
        apply hne
        rw [haeq, ← h]
        simp
  choose t htS htpos using ht_exists
  let t0 : Fin n → ℤ := ∑ j, t j
  have ht0S : t0 ∈ S := sum_mem fun j _ => htS j
  have hpos_t0 : ∀ k, 0 < ∑ i, vv k i * t0 i := by
    intro k
    have hform : ∑ i, vv k i * t0 i = ∑ j, ∑ i, vv k i * t j i := by
      calc ∑ i, vv k i * t0 i = ∑ i, ∑ j, vv k i * t j i := by
            apply Finset.sum_congr rfl
            intro i _
            have ht0i : t0 i = ∑ j, t j i := Finset.sum_apply i Finset.univ t
            rw [ht0i, Finset.mul_sum]
        _ = ∑ j, ∑ i, vv k i * t j i := Finset.sum_comm
    have hterm_nonneg : ∀ j ∈ Finset.univ, 0 ≤ ∑ i, vv k i * t j i :=
      fun j _ => (hLcut _).mp (htS j) _ (hvv_mem k)
    have hle := Finset.single_le_sum hterm_nonneg (Finset.mem_univ k)
    rw [hform]
    linarith [htpos k, hle]
  -- The facet points xj (outside the j-th halfspace) and sf j on the j-th hyperplane.
  have hx_exists : ∀ j, ∃ x : Fin n → ℤ, (∀ w ∈ L, w ≠ vv j → 0 ≤ ∑ i, w i * x i) ∧
      ∑ i, vv j i * x i < 0 := fun j => hirr _ (hvv_mem j)
  choose xj hxj_ge hxj_neg using hx_exists
  let sf : Fin m → Fin n → ℤ := fun j =>
    (∑ i, vv j i * t0 i).toNat • xj j + (-(∑ i, vv j i * xj j i)).toNat • t0
  have hsf_apply : ∀ (v : Fin n → ℤ) (j : Fin m),
      ∑ i, v i * sf j i =
        (∑ i, vv j i * t0 i) * (∑ i, v i * xj j i) +
          (-(∑ i, vv j i * xj j i)) * (∑ i, v i * t0 i) := by
    intro v j
    have hA : ((∑ i, vv j i * t0 i).toNat : ℤ) = ∑ i, vv j i * t0 i :=
      Int.toNat_of_nonneg (hpos_t0 j).le
    have hB : ((-(∑ i, vv j i * xj j i)).toNat : ℤ) = -(∑ i, vv j i * xj j i) :=
      Int.toNat_of_nonneg (neg_pos.mpr (hxj_neg j)).le
    calc ∑ i, v i * sf j i
        = ∑ i, v i * (((∑ i, vv j i * t0 i).toNat : ℤ) * xj j i +
            ((-(∑ i, vv j i * xj j i)).toNat : ℤ) * t0 i) := by
          apply Finset.sum_congr rfl
          intro i _
          simp [sf, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      _ = ((∑ i, vv j i * t0 i).toNat : ℤ) * (∑ i, v i * xj j i) +
            ((-(∑ i, vv j i * xj j i)).toNat : ℤ) * (∑ i, v i * t0 i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (∑ i, vv j i * t0 i) * (∑ i, v i * xj j i) +
            (-(∑ i, vv j i * xj j i)) * (∑ i, v i * t0 i) := by rw [hA, hB]
  -- Points where each form equals 1, via Bezout and gcd = 1.
  have hxx_exists : ∀ j, ∃ y : Fin n → ℤ, ∑ i, vv j i * y i = 1 := by
    intro j
    obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul Finset.univ (vv j)
    refine ⟨g, ?_⟩
    have h1 : gcdv (vv j) = 1 := hLprim _ (hvv_mem j)
    rw [← hg]
    exact h1
  choose xx hxx using hxx_exists
  have hsfS : ∀ j, sf j ∈ S := by
    intro j
    apply (hLcut _).mpr
    intro w hw
    obtain ⟨k, hk⟩ := e.surjective ⟨w, hw⟩
    have hwk : vv k = w := congrArg Subtype.val hk
    rw [← hwk, hsf_apply]
    by_cases hkj : k = j
    · subst hkj
      have hz : (∑ i, vv k i * t0 i) * (∑ i, vv k i * xj k i) +
          (-(∑ i, vv k i * xj k i)) * (∑ i, vv k i * t0 i) = 0 := by ring
      linarith
    · have h1 : 0 ≤ ∑ i, vv k i * xj j i :=
        hxj_ge j _ (hvv_mem k) (fun h => hkj (hvv_inj h))
      have h2 : 0 < ∑ i, vv k i * t0 i := hpos_t0 k
      have hA : 0 ≤ ∑ i, vv j i * t0 i := (hpos_t0 j).le
      have hB : 0 < -(∑ i, vv j i * xj j i) := neg_pos.mpr (hxj_neg j)
      exact add_nonneg (mul_nonneg hA h1) (mul_pos hB h2).le
  refine ⟨m, fun j => {
    toFun := fun x => ∑ i, vv j i * x i
    map_zero' := by simp
    map_add' := by
      intro x y
      simp [mul_add, Finset.sum_add_distrib] }, sf, xx, ?_, hsfS, ?_, ?_, ?_⟩
  · intro x
    rw [hLcut x]
    constructor
    · intro hx j
      exact hx _ (hvv_mem j)
    · intro hx v hv
      obtain ⟨j, hj⟩ := e.surjective ⟨v, hv⟩
      have hvj : vv j = v := congrArg Subtype.val hj
      rw [← hvj]
      exact hx j
  · intro j
    show ∑ i, vv j i * sf j i = 0
    rw [hsf_apply]
    ring
  · intro j k hkj
    show 0 < ∑ i, vv k i * sf j i
    rw [hsf_apply]
    have h1 : 0 ≤ ∑ i, vv k i * xj j i :=
      hxj_ge j _ (hvv_mem k) (fun h => hkj (hvv_inj h))
    have h2 : 0 < ∑ i, vv k i * t0 i := hpos_t0 k
    have hA : 0 ≤ ∑ i, vv j i * t0 i := (hpos_t0 j).le
    have hB : 0 < -(∑ i, vv j i * xj j i) := neg_pos.mpr (hxj_neg j)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hA h1) (mul_pos hB h2)
  · intro j
    show ∑ i, vv j i * xx j i = 1
    exact hxx j

end HodgeAtoms
