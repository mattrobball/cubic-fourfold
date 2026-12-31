module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finsupp.Defs
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.convolution_sum

public section

namespace HodgeAtoms

/-- An integer scalar times a complex scalar is the complex scalar given by
the cast integer times the complex scalar. -/
theorem zsmul_smul_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℤ) (c : ℂ) (x : V) :
    n • (c • x) = ((n : ℂ) * c) • x := by
  rw [mul_smul, Int.cast_smul_eq_zsmul]

open scoped Classical in
/-- The images-side convolution (zero on repeated odd variables, signed sums
over pairs `m₀ + m₂ = m`) is the single sum over `(d₀, m₀, q)` of the signed
coefficient times the value at `m - m₀`. -/
theorem convolution_images_eq_single {D J A V : Type*} [LinearOrder J]
    [AddCommGroup V] [Module ℂ V] (θ : J → ℤ) {m : J →₀ ℕ}
    (k : D → (J →₀ ℕ) → A → ℂ) (v : D → (J →₀ ℕ) → A → V)
    (hq : ∀ d0 m0, {q : A | k d0 m0 q ≠ 0}.Finite)
    (hfin : {t : D × (J →₀ ℕ) × A | k t.1 t.2.1 t.2.2 ≠ 0 ∧ t.2.1 ≤ m ∧
      v t.1 (m - t.2.1) t.2.2 ≠ 0}.Finite) :
    (if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          ∑ᶠ q, k s.1 s.2.1.1 q • v s.1 s.2.1.2 q)
    = ∑ᶠ t : D × (J →₀ ℕ) × A,
        (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
            bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
            else 0 : ℤ) : ℂ) * k t.1 t.2.1 t.2.2) • v t.1 (m - t.2.1) t.2.2 := by
  classical
  by_cases hodd : ∃ i, Odd (θ i) ∧ 1 < m i
  · rw [ite_eq_left hodd]
    refine (finsum_eq_zero_of_forall_eq_zero fun t => ?_).symm
    by_cases hle : t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1
    · obtain ⟨j, hj, hgt⟩ := hodd
      exact absurd hgt (not_lt.mpr (hle.2 j hj))
    · rw [ite_eq_right hle]
      simp only [Int.cast_zero, zero_mul, zero_smul]
  · rw [ite_eq_right hodd]
    have hoddfree : ∀ j, Odd (θ j) → m j ≤ 1 :=
      fun j hj => not_lt.mp (fun hgt => hodd ⟨j, hj, hgt⟩)
    set signS : (J →₀ ℕ) → (J →₀ ℕ) → ℤ := fun m0 m2 =>
      if m0 ≤ m then bulkKoszulSign θ
        (m0.toMultiset.sort (fun a b : J => a ≤ b) ++
          m2.toMultiset.sort (fun a b : J => a ≤ b)).get else 0 with hsignSdef
    set g : D → (J →₀ ℕ) → A → V :=
      fun d0 m0 q => k d0 m0 q • v d0 (m - m0) q with hgdef
    have hg0 : ∀ (d0 : D) (m0 : J →₀ ℕ) (q : A), ¬ m0 ≤ m →
        signS m0 (m - m0) • g d0 m0 q = 0 := by
      intro d0 m0 q hm0
      simp only [hsignSdef, ite_eq_right hm0, zero_smul]
    have hgfinq : ∀ (d0 : D) (m0 : J →₀ ℕ), {q : A | g d0 m0 q ≠ 0}.Finite := by
      intro d0 m0
      apply Set.Finite.subset (hq d0 m0)
      intro q hqg hk
      exact hqg (by simp only [hgdef, hk, zero_smul])
    have hgfin : {t : D × (J →₀ ℕ) × A |
        signS t.2.1 (m - t.2.1) • g t.1 t.2.1 t.2.2 ≠ 0}.Finite := by
      refine hfin.subset fun t ht => ⟨?_, ?_, ?_⟩
      · intro hk0; exact ht (by simp only [hgdef, hk0, zero_smul, smul_zero])
      · by_contra hle; exact ht (by simp only [hsignSdef, ite_eq_right hle, zero_smul])
      · intro hv0; exact ht (by simp only [hgdef, hv0, smul_zero, smul_zero])
    calc (∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign θ (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            ∑ᶠ q, k s.1 s.2.1.1 q • v s.1 s.2.1.2 q)
        = ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
            signS s.2.1.1 s.2.1.2 • ∑ᶠ q, g s.1 s.2.1.1 q :=
          finsum_congr fun s => by
            have hm0le : s.2.1.1 ≤ m := by
              intro j
              have hjm : (s.2.1.1 + s.2.1.2) j = m j := by rw [s.2.2]
              show s.2.1.1 j ≤ m j
              rw [← hjm]
              exact Nat.le_add_right _ _
            have hm2 : m - s.2.1.1 = s.2.1.2 := by
              ext j
              have hj : s.2.1.1 j + s.2.1.2 j = m j := by
                have hjm : (s.2.1.1 + s.2.1.2) j = m j := by rw [s.2.2]
                exact hjm
              show m j - s.2.1.1 j = s.2.1.2 j; omega
            simp only [hsignSdef, hgdef, ite_eq_left hm0le, hm2]
      _ = ∑ᶠ t : D × (J →₀ ℕ) × A, signS t.2.1 (m - t.2.1) • g t.1 t.2.1 t.2.2 :=
          finsum_convolution_eq signS g hg0 hgfinq hgfin
      _ = _ := finsum_congr fun t => by
            simp only [hsignSdef, hgdef]
            by_cases hle : t.2.1 ≤ m
            · have hle2 : t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 := ⟨hle, hoddfree⟩
              rw [ite_eq_left hle, ite_eq_left hle2]
              exact zsmul_smul_eq _ _ _
            · have hnot : ¬ (t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1) :=
                fun h => hle h.1
              rw [ite_eq_right hle, ite_eq_right hnot]
              simp only [Int.cast_zero, zero_mul, zero_smul]

open scoped Classical in
/-- The master-side convolution (zero on repeated odd variables, signed sums
over pairs `d₀ + d' = d` and `m₀ + m₂ = m`) is the single sum over
`(d₀, m₀, q)` of the signed coefficient times the value at the unique `d'`
with `d₀ + d' = d`, when one exists. -/
theorem convolution_master_eq_single {D J A V : Type*} [AddCommMonoid D] [LinearOrder J]
    [AddCommGroup V] [Module ℂ V] (θ : J → ℤ)
    (hcancel : ∀ {a b c : D}, a + b = a + c → b = c) {d : D} {m : J →₀ ℕ}
    (k : D → (J →₀ ℕ) → A → ℂ) (v : D → (J →₀ ℕ) → A → V)
    (hq : ∀ d0 m0, {q : A | k d0 m0 q ≠ 0}.Finite)
    (hfin : {t : D × (J →₀ ℕ) × A | k t.1 t.2.1 t.2.2 ≠ 0 ∧ t.2.1 ≤ m ∧
      ∃ d', d = t.1 + d' ∧ v d' (m - t.2.1) t.2.2 ≠ 0}.Finite) :
    (if ∃ i, Odd (θ i) ∧ 1 < m i then 0 else
      ∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
        (bulkKoszulSign θ (s.1.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          ∑ᶠ q, k s.1.1.1 s.1.2.1 q • v s.1.1.2 s.1.2.2 q)
    = ∑ᶠ t : D × (J →₀ ℕ) × A,
        if h : ∃ d', d = t.1 + d' then
          (((if t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 then
              bulkKoszulSign θ (t.2.1.toMultiset.sort ++ (m - t.2.1).toMultiset.sort).get
              else 0 : ℤ) : ℂ) * k t.1 t.2.1 t.2.2) • v h.choose (m - t.2.1) t.2.2
        else 0 := by
  classical
  by_cases hodd : ∃ i, Odd (θ i) ∧ 1 < m i
  · rw [ite_eq_left hodd]
    refine (finsum_eq_zero_of_forall_eq_zero fun t => ?_).symm
    by_cases hd : ∃ d', d = t.1 + d'
    · rw [dite_eq_left hd]
      by_cases hle : t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1
      · obtain ⟨j, hj, hgt⟩ := hodd
        exact absurd hgt (not_lt.mpr (hle.2 j hj))
      · rw [ite_eq_right hle]
        simp only [Int.cast_zero, zero_mul, zero_smul]
    · rw [dite_eq_right hd]
  · rw [ite_eq_right hodd]
    have hoddfree : ∀ j, Odd (θ j) → m j ≤ 1 :=
      fun j hj => not_lt.mp (fun hgt => hodd ⟨j, hj, hgt⟩)
    set signS : (J →₀ ℕ) → (J →₀ ℕ) → ℤ := fun m0 m2 =>
      if m0 ≤ m then bulkKoszulSign θ
        (m0.toMultiset.sort (fun a b : J => a ≤ b) ++
          m2.toMultiset.sort (fun a b : J => a ≤ b)).get else 0 with hsignSdef
    set gM : D → D → (J →₀ ℕ) → (J →₀ ℕ) → A → V :=
      fun d0 d' m0 m' q => k d0 m0 q • v d' m' q with hgMdef
    have hg0 : ∀ (d0 d' : D) (m0 : J →₀ ℕ) (q : A), ¬ m0 ≤ m →
        signS m0 (m - m0) • gM d0 d' m0 (m - m0) q = 0 := by
      intro d0 d' m0 q hm0
      simp only [hsignSdef, ite_eq_right hm0, zero_smul]
    have hgfinq : ∀ (d0 d' : D) (m0 m' : J →₀ ℕ), {q : A | gM d0 d' m0 m' q ≠ 0}.Finite := by
      intro d0 d' m0 m'
      apply Set.Finite.subset (hq d0 m0)
      intro q hqg hk
      exact hqg (by simp only [hgMdef, hk, zero_smul])
    have hgfin : {t : D × (J →₀ ℕ) × A |
        (if h : ∃ d', d = t.1 + d' then
          signS t.2.1 (m - t.2.1) • gM t.1 h.choose t.2.1 (m - t.2.1) t.2.2
        else 0) ≠ 0}.Finite := by
      refine hfin.subset fun t ht => ?_
      have hd : ∃ d', d = t.1 + d' := by
        by_contra hc
        exact ht (dite_eq_right hc)
      refine ⟨?_, ?_, hd.choose, hd.choose_spec, ?_⟩
      · intro hk0
        exact ht (by rw [dite_eq_left hd]; simp only [hgMdef, hk0, zero_smul, smul_zero])
      · by_contra hle
        exact ht (by rw [dite_eq_left hd]; simp only [hsignSdef, ite_eq_right hle, zero_smul])
      · intro hv0
        exact ht (by rw [dite_eq_left hd]; simp only [hgMdef, hv0, smul_zero, smul_zero])
    calc (∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
          (bulkKoszulSign θ (s.1.2.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.1.2.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            ∑ᶠ q, k s.1.1.1 s.1.2.1 q • v s.1.1.2 s.1.2.2 q)
        = ∑ᶠ s : {s : (D × D) × ((J →₀ ℕ) × (J →₀ ℕ)) // s.1.1 + s.1.2 = d ∧ s.2.1 + s.2.2 = m},
            signS s.1.2.1 s.1.2.2 • ∑ᶠ q, gM s.1.1.1 s.1.1.2 s.1.2.1 s.1.2.2 q :=
          finsum_congr fun s => by
            have hm0le : s.1.2.1 ≤ m := by
              intro j
              have hjm : (s.1.2.1 + s.1.2.2) j = m j := by rw [s.2.2]
              show s.1.2.1 j ≤ m j
              rw [← hjm]
              exact Nat.le_add_right _ _
            simp only [hsignSdef, hgMdef, ite_eq_left hm0le]
      _ = ∑ᶠ t : D × (J →₀ ℕ) × A,
            (if h : ∃ d', d = t.1 + d' then
              signS t.2.1 (m - t.2.1) • gM t.1 h.choose t.2.1 (m - t.2.1) t.2.2
            else 0) :=
          finsum_convolution_eq_master hcancel signS gM hg0 hgfinq hgfin
      _ = _ := finsum_congr fun t => by
            by_cases hd : ∃ d', d = t.1 + d'
            · rw [dite_eq_left hd, dite_eq_left hd]
              simp only [hsignSdef, hgMdef]
              by_cases hle : t.2.1 ≤ m
              · have hle2 : t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1 := ⟨hle, hoddfree⟩
                rw [ite_eq_left hle, ite_eq_left hle2]
                exact zsmul_smul_eq _ _ _
              · have hnot : ¬ (t.2.1 ≤ m ∧ ∀ j, Odd (θ j) → m j ≤ 1) :=
                  fun h => hle h.1
                rw [ite_eq_right hle, ite_eq_right hnot]
                simp only [Int.cast_zero, zero_mul, zero_smul]
            · rw [dite_eq_right hd, dite_eq_right hd]

end HodgeAtoms
