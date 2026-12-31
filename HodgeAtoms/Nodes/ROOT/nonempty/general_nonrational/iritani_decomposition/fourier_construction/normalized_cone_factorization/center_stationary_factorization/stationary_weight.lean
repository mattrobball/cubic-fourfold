module

public import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Finsupp
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- The weight of a pole order `k`, a curve class `q` and a bulk monomial `m` that belongs to a
superadditive pole bound: it is superadditive, nonnegative on the allowed exponents, bounded below
by a positive constant away from zero, and for each bound only finitely many pairs of a class and
a monomial carry an allowed exponent of smaller weight. -/
theorem stationaryWeight_properties {Q J : Type*} [AddCommMonoid Q]
    (QW : AddSubmonoid Q) (wt : Q → ℝ) (hwt0 : wt 0 = 0)
    (hwtadd : ∀ q ∈ QW, ∀ q' ∈ QW, wt (q + q') = wt q + wt q')
    (hwtpos : ∀ q ∈ QW, q ≠ 0 → 0 < wt q)
    (hwtfin : ∀ B : ℝ, {q | q ∈ QW ∧ wt q < B}.Finite)
    (jw : J → ℕ) (hjw : ∀ B : ℕ, {a | jw a < B}.Finite)
    (bound : Q → (J →₀ ℕ) → ℕ) (hb0 : bound 0 0 = 0)
    (hbadd : ∀ q ∈ QW, ∀ q' ∈ QW, ∀ m m', bound q m + bound q' m' ≤ bound (q + q') (m + m')) :
    let V : ℤ → Q → (J →₀ ℕ) → ℝ := fun k q m =>
      k + bound q m + wt q + m.sum fun a e => (e : ℝ) * (1 + jw a)
    let allowed : ℤ → Q → (J →₀ ℕ) → Prop := fun k q m => q ∈ QW ∧ -(bound q m : ℤ) ≤ k
    allowed 0 0 0 ∧
    (∀ k q m k' q' m', allowed k q m → allowed k' q' m' →
      allowed (k + k') (q + q') (m + m') ∧
      V k q m + V k' q' m' ≤ V (k + k') (q + q') (m + m')) ∧
    (∀ k q m, allowed k q m → 0 ≤ V k q m) ∧
    (∃ δ > 0, ∀ k q m, allowed k q m → (k, q, m) ≠ (0, 0, 0) → δ ≤ V k q m) ∧
    ∀ B : ℝ, {p : Q × (J →₀ ℕ) | ∃ k, allowed k p.1 p.2 ∧ V k p.1 p.2 < B}.Finite := by
  classical
  let S : (J →₀ ℕ) → ℝ := fun m => m.sum fun a e => (e : ℝ) * (1 + jw a)
  let V : ℤ → Q → (J →₀ ℕ) → ℝ := fun k q m =>
    k + bound q m + wt q + m.sum fun a e => (e : ℝ) * (1 + jw a)
  let allowed : ℤ → Q → (J →₀ ℕ) → Prop := fun k q m => q ∈ QW ∧ -(bound q m : ℤ) ≤ k
  change allowed 0 0 0 ∧
    (∀ k q m k' q' m', allowed k q m → allowed k' q' m' →
      allowed (k + k') (q + q') (m + m') ∧
      V k q m + V k' q' m' ≤ V (k + k') (q + q') (m + m')) ∧
    (∀ k q m, allowed k q m → 0 ≤ V k q m) ∧
    (∃ δ > 0, ∀ k q m, allowed k q m → (k, q, m) ≠ (0, 0, 0) → δ ≤ V k q m) ∧
    ∀ B : ℝ, {p : Q × (J →₀ ℕ) | ∃ k, allowed k p.1 p.2 ∧ V k p.1 p.2 < B}.Finite
  have hVS : ∀ (k : ℤ) (q : Q) (m : J →₀ ℕ),
      V k q m = (k : ℝ) + (bound q m : ℝ) + wt q + S m := by
    intro k q m
    rfl
  have hS_zero : S 0 = 0 := by
    dsimp only [S]
    simp
  have hS_add : ∀ m m' : J →₀ ℕ, S (m + m') = S m + S m' := by
    intro m m'
    dsimp only [S]
    exact Finsupp.sum_add_index'
      (fun a => by simp)
      (fun a b₁ b₂ => by rw [Nat.cast_add, add_mul])
  have hS_nonneg : ∀ m : J →₀ ℕ, 0 ≤ S m := by
    intro m
    dsimp only [S]
    apply Finsupp.sum_nonneg'
    intro a
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg zero_le_one (Nat.cast_nonneg _))
  have hS_pos : ∀ m : J →₀ ℕ, m ≠ 0 → 0 < S m := by
    intro m hm
    dsimp only [S]
    refine Finsupp.sum_pos (f := m) ?_ hm
    intro a ha
    have ha0 : m a ≠ 0 := (Finsupp.mem_support_iff).mp ha
    have hpa : (0 : ℝ) < (m a : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero ha0
    have hpb : (0 : ℝ) < 1 + (jw a : ℝ) :=
      add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
    exact mul_pos hpa hpb
  have hkb_nonneg : ∀ (k : ℤ) (q : Q) (m : J →₀ ℕ), allowed k q m →
      0 ≤ (k : ℝ) + (bound q m : ℝ) := by
    intro k q m hk
    obtain ⟨hq, hkb⟩ := hk
    have hkbR : -((bound q m : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hkb
    have h := add_le_add_right hkbR ((bound q m : ℕ) : ℝ)
    linarith
  have hwt_nonneg : ∀ q : Q, q ∈ QW → 0 ≤ wt q := by
    intro q hq
    by_cases hq0 : q = 0
    · rw [hq0, hwt0]
    · exact (hwtpos q hq hq0).le
  have h0 : allowed 0 0 0 := by
    refine ⟨QW.zero_mem, ?_⟩
    rw [hb0]
    simp
  have hsum : ∀ k q m k' q' m', allowed k q m → allowed k' q' m' →
      allowed (k + k') (q + q') (m + m') ∧
      V k q m + V k' q' m' ≤ V (k + k') (q + q') (m + m') := by
    intro k q m k' q' m' hk hk'
    obtain ⟨hq, hkb⟩ := hk
    obtain ⟨hq', hkb'⟩ := hk'
    have hqq' : q + q' ∈ QW := QW.add_mem hq hq'
    have hb := hbadd q hq q' hq' m m'
    constructor
    · refine ⟨hqq', ?_⟩
      have hbZ : (bound (q + q') (m + m') : ℤ) ≥
          (bound q m : ℤ) + (bound q' m' : ℤ) := by exact_mod_cast hb
      omega
    · have hwt := hwtadd q hq q' hq'
      have hSadd := hS_add m m'
      have hbR : (bound q m : ℝ) + (bound q' m' : ℝ) ≤
          (bound (q + q') (m + m') : ℝ) := by exact_mod_cast hb
      rw [hVS k q m, hVS k' q' m', hVS (k + k') (q + q') (m + m')]
      rw [hwt, hSadd]
      push_cast
      linarith
  have hnonneg : ∀ k q m, allowed k q m → 0 ≤ V k q m := by
    intro k q m hk
    have hkbR := hkb_nonneg k q m hk
    obtain ⟨hq, hkb⟩ := hk
    have hwt_nn := hwt_nonneg q hq
    have hSnn := hS_nonneg m
    rw [hVS k q m]
    linarith
  have hfin : ∀ B : ℝ, {p : Q × (J →₀ ℕ) |
      ∃ k, allowed k p.1 p.2 ∧ V k p.1 p.2 < B}.Finite := by
    intro B
    obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
    let N : ℕ := n + 1
    have hBN : B < (N : ℝ) := by
      have h1 : B < (n : ℝ) := lt_of_le_of_lt (le_max_left B 0) hn
      have h2 : (n : ℝ) < (N : ℝ) := by
        dsimp only [N]
        exact_mod_cast Nat.lt_succ_self n
      exact lt_trans h1 h2
    have hNpos : 0 < N := by
      dsimp only [N]; exact Nat.succ_pos n
    let Qfin : Finset Q := (hwtfin B).toFinset
    let Mfin : Finset (J →₀ ℕ) :=
      Finset.finsupp (hjw N).toFinset (fun _ => Finset.range N)
    refine (Qfin.product Mfin).finite_toSet.subset ?_
    intro p hp
    obtain ⟨k, hk, hlt⟩ := hp
    have hkbR := hkb_nonneg k p.1 p.2 hk
    obtain ⟨hqQW, hkb⟩ := hk
    have hwt_nn := hwt_nonneg p.1 hqQW
    have hSnn := hS_nonneg p.2
    have hwt_le : wt p.1 ≤ V k p.1 p.2 := by
      rw [hVS k p.1 p.2]
      linarith
    have hqB : wt p.1 < B := lt_of_le_of_lt hwt_le hlt
    have hSlt : S p.2 < B := by
      rw [hVS k p.1 p.2] at hlt
      linarith
    have hterm_bounds : ∀ a : J, p.2 a ≠ 0 → jw a < N ∧ p.2 a < N := by
      intro a ha0
      have ha_supp : a ∈ p.2.support := Finsupp.mem_support_iff.mpr ha0
      have he1 : (1 : ℝ) ≤ (p.2 a : ℝ) := by
        have hpos : 0 < p.2 a := Nat.pos_of_ne_zero ha0
        exact_mod_cast hpos
      have hw_nn : (0 : ℝ) ≤ 1 + (jw a : ℝ) :=
        add_nonneg zero_le_one (Nat.cast_nonneg _)
      have hw1 : (1 : ℝ) ≤ 1 + (jw a : ℝ) :=
        le_add_of_nonneg_right (Nat.cast_nonneg (jw a))
      have hle_total :
          ((Finsupp.single a (p.2 a)).sum (fun i e => (e : ℝ) * (1 + jw i))) ≤ S p.2 := by
        dsimp only [S]
        refine Finsupp.single_le_sum (f := p.2)
          (g := fun i e => (e : ℝ) * (1 + jw i)) ?_ a
        intro i e
        exact mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg zero_le_one (Nat.cast_nonneg _))
      have hsingle :
          (Finsupp.single a (p.2 a)).sum (fun i e => (e : ℝ) * (1 + jw i)) =
            (p.2 a : ℝ) * (1 + (jw a : ℝ)) := by
        exact Finsupp.sum_single_index (a := a) (b := p.2 a)
          (h := fun i e => (e : ℝ) * (1 + jw i)) (by simp)
      have hterm_le : ((p.2 a : ℝ) * (1 + (jw a : ℝ))) ≤ S p.2 := by
        rwa [← hsingle]
      have hterm_lt : ((p.2 a : ℝ) * (1 + (jw a : ℝ))) < B :=
        lt_of_le_of_lt hterm_le hSlt
      have hjw_le_term : 1 + (jw a : ℝ) ≤ (p.2 a : ℝ) * (1 + (jw a : ℝ)) := by
        calc
          1 + (jw a : ℝ) = (1 : ℝ) * (1 + (jw a : ℝ)) := by rw [one_mul]
          _ ≤ (p.2 a : ℝ) * (1 + (jw a : ℝ)) :=
            mul_le_mul_of_nonneg_right he1 hw_nn
      have hpa_le_term : (p.2 a : ℝ) ≤ (p.2 a : ℝ) * (1 + (jw a : ℝ)) := by
        calc
          (p.2 a : ℝ) = (p.2 a : ℝ) * 1 := by rw [mul_one]
          _ ≤ (p.2 a : ℝ) * (1 + (jw a : ℝ)) :=
            mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg _)
      have hjw_lt_N : jw a < N := by
        have hreal : (jw a : ℝ) < (N : ℝ) := by
          have hltB : (jw a : ℝ) < B := by
            have htmp : (jw a : ℝ) < 1 + (jw a : ℝ) := by linarith
            exact lt_of_le_of_lt (le_trans (le_of_lt htmp) hjw_le_term) hterm_lt
          exact lt_trans hltB hBN
        exact_mod_cast hreal
      have hpa_lt_N : p.2 a < N := by
        have hreal : (p.2 a : ℝ) < (N : ℝ) := by
          exact lt_trans (lt_of_le_of_lt hpa_le_term hterm_lt) hBN
        exact_mod_cast hreal
      exact ⟨hjw_lt_N, hpa_lt_N⟩
    have hqmem : p.1 ∈ Qfin := by
      dsimp only [Qfin]
      exact (Set.Finite.mem_toFinset (hwtfin B)).mpr ⟨hqQW, hqB⟩
    have hmmem : p.2 ∈ Mfin := by
      dsimp only [Mfin]
      rw [Finset.mem_finsupp_iff]
      constructor
      · intro a ha
        rw [Set.Finite.mem_toFinset]
        exact (hterm_bounds a (Finsupp.mem_support_iff.mp ha)).1
      · intro i hi
        rw [Finset.mem_range]
        by_cases hi0 : p.2 i = 0
        · rw [hi0]; exact hNpos
        · exact (hterm_bounds i hi0).2
    exact Finset.mem_product.mpr ⟨hqmem, hmmem⟩
  have hconst : ∃ δ > 0, ∀ k q m, allowed k q m → (k, q, m) ≠ (0, 0, 0) → δ ≤ V k q m := by
    let T : Finset (Q × (J →₀ ℕ)) := (hfin 1).toFinset
    have hTmem : ∀ p : Q × (J →₀ ℕ),
        p ∈ T ↔ ∃ k, allowed k p.1 p.2 ∧ V k p.1 p.2 < 1 := by
      intro p
      dsimp only [T]
      exact Set.Finite.mem_toFinset (hfin 1)
    let W : Q × (J →₀ ℕ) → ℝ := fun p => wt p.1 + S p.2
    let Tpos : Finset (Q × (J →₀ ℕ)) :=
      T.filter (fun p => p ≠ ((0 : Q), (0 : J →₀ ℕ)))
    have hWpos : ∀ p ∈ Tpos, 0 < W p := by
      intro p hp
      have hpT : p ∈ T := (Finset.mem_filter.mp hp).1
      have hpne : p ≠ ((0 : Q), (0 : J →₀ ℕ)) := (Finset.mem_filter.mp hp).2
      obtain ⟨k, hk, hVlt⟩ := (hTmem p).mp hpT
      obtain ⟨hqQW, hkb⟩ := hk
      by_cases hq0 : p.1 = 0
      · have hm0 : p.2 ≠ 0 := by
          intro hm0eq
          apply hpne
          exact Prod.ext hq0 hm0eq
        dsimp only [W]
        have hwt0' : wt p.1 = 0 := by rw [hq0, hwt0]
        rw [hwt0', zero_add]
        exact hS_pos p.2 hm0
      · have hwt_pos : 0 < wt p.1 := hwtpos p.1 hqQW hq0
        dsimp only [W]
        have hSnn := hS_nonneg p.2
        linarith
    let R : Finset ℝ := insert (1 : ℝ) (Tpos.image W)
    have hRne : R.Nonempty := ⟨1, by simp [R]⟩
    have hRpos : ∀ x ∈ R, 0 < x := by
      intro x hx
      dsimp only [R] at hx
      rw [Finset.mem_insert] at hx
      rcases hx with hx1 | hximg
      · rw [hx1]; exact zero_lt_one
      · rw [Finset.mem_image] at hximg
        obtain ⟨p, hpTpos, rfl⟩ := hximg
        exact hWpos p hpTpos
    let δ : ℝ := R.min' hRne
    have hδpos : 0 < δ := by
      dsimp only [δ]
      exact hRpos _ (Finset.min'_mem R hRne)
    have hδle1 : δ ≤ 1 := by
      dsimp only [δ]
      exact Finset.min'_le R 1 (by simp [R])
    refine ⟨δ, hδpos, ?_⟩
    intro k q m hk hne
    by_cases hp0 : (q, m) = ((0 : Q), (0 : J →₀ ℕ))
    · have hq0 : q = 0 := congrArg Prod.fst hp0
      have hm0 : m = 0 := congrArg Prod.snd hp0
      subst hq0
      subst hm0
      have hk_nonneg : 0 ≤ k := by
        have hkb := hk.2
        rw [hb0] at hkb
        simpa using hkb
      have hkne : k ≠ 0 := by
        intro hk0eq
        apply hne
        simp [hk0eq]
      have hkge1 : (1 : ℤ) ≤ k := by omega
      have hVeq : V k 0 0 = (k : ℝ) := by
        rw [hVS k 0 0]
        simp [hS_zero, hb0, hwt0]
      have hVge1 : (1 : ℝ) ≤ V k 0 0 := by
        rw [hVeq]
        exact_mod_cast hkge1
      linarith
    · by_cases hVlt : V k q m < 1
      · have hpT : (q, m) ∈ T := (hTmem (q, m)).mpr ⟨k, hk, hVlt⟩
        have hpTpos : (q, m) ∈ Tpos := by
          dsimp only [Tpos]
          rw [Finset.mem_filter]
          exact ⟨hpT, hp0⟩
        have hWmem : W (q, m) ∈ R := by
          dsimp only [R]
          rw [Finset.mem_insert]
          right
          rw [Finset.mem_image]
          exact ⟨(q, m), hpTpos, rfl⟩
        have hδleW : δ ≤ W (q, m) := Finset.min'_le R _ hWmem
        have hWleV : W (q, m) ≤ V k q m := by
          have hkbR := hkb_nonneg k q m hk
          rw [hVS k q m]
          dsimp only [W]
          linarith
        linarith
      · have hVge1 : 1 ≤ V k q m := le_of_not_gt hVlt
        linarith
  refine ⟨h0, hsum, hnonneg, hconst, hfin⟩

end HodgeAtoms
