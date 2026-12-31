module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

variable {P J : Type*} [AddCommGroup P] [LinearOrder J]

/-- The linear cone: exponents `((l, k), m)` whose class `l` is effective, with the bound
`-(C * (rk l + |m|)) ≤ k`. -/
def linearCone (Eff : AddSubmonoid P) (rk : P →+ ℤ) (C : ℕ) :
    AddSubmonoid ((P × ℤ) × (J →₀ ℕ)) where
  carrier := {x | x.1.1 ∈ Eff ∧ -((C : ℤ) * (rk x.1.1 + (x.2.degree : ℤ))) ≤ x.1.2}
  zero_mem' := ⟨Eff.zero_mem, by simp⟩
  add_mem' := by
    rintro ⟨⟨l₁, k₁⟩, m₁⟩ ⟨⟨l₂, k₂⟩, m₂⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨Eff.add_mem h1 h3, ?_⟩
    show -((C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ))) ≤ k₁ + k₂
    rw [map_add, map_add]
    push_cast
    nlinarith [h2, h4]

omit [LinearOrder J] in
/-- Membership in the linear cone, unfolded. -/
theorem mem_linearCone (Eff : AddSubmonoid P) (rk : P →+ ℤ) (C : ℕ)
    (x : (P × ℤ) × (J →₀ ℕ)) :
    x ∈ linearCone Eff rk C ↔
      x.1.1 ∈ Eff ∧ -((C : ℤ) * (rk x.1.1 + (x.2.degree : ℤ))) ≤ x.1.2 := Iff.rfl

/-- The rank of a linear-cone exponent: `(C+1)` times the bound plus the exponent drop. -/
def linearRank (rk : P →+ ℤ) (C : ℕ) : (P × ℤ) × (J →₀ ℕ) →+ ℤ where
  toFun x := (C + 1 : ℤ) * (rk x.1.1 + (x.2.degree : ℤ)) + x.1.2
  map_zero' := by simp
  map_add' a b := by
    show (C + 1 : ℤ) * (rk (a.1.1 + b.1.1) + ((a.2 + b.2).degree : ℤ)) + (a.1.2 + b.1.2) = _
    rw [map_add, map_add]
    push_cast
    ring

omit [LinearOrder J] in
theorem linearRank_apply (rk : P →+ ℤ) (C : ℕ) (x : (P × ℤ) × (J →₀ ℕ)) :
    linearRank rk C x = (C + 1 : ℤ) * (rk x.1.1 + (x.2.degree : ℤ)) + x.1.2 := by rfl

theorem rk_nonneg_of_mem {Eff : AddSubmonoid P} {rk : P →+ ℤ}
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) {l : P} (hl : l ∈ Eff) : 0 ≤ rk l := by
  by_cases h : l = 0
  · rw [h, map_zero]
  · exact (hrk l hl h).le

omit [LinearOrder J] in
/-- The degree of a nonzero monomial is positive. -/
theorem degree_pos {m : J →₀ ℕ} (hm : m ≠ 0) : 0 < m.degree := by
  apply Nat.pos_of_ne_zero
  intro h
  exact hm ((Finsupp.degree_eq_zero_iff _).mp h)

theorem linearRank_pos {Eff : AddSubmonoid P} {rk : P →+ ℤ}
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) {C : ℕ} {x : (P × ℤ) × (J →₀ ℕ)}
    (hx : x ∈ linearCone Eff rk C) (hx0 : x ≠ 0) : 0 < linearRank rk C x := by
  obtain ⟨⟨l, k⟩, m⟩ := x
  obtain ⟨h1, h2⟩ := (mem_linearCone Eff rk C ((l, k), m)).mp hx
  have hrk' : 0 ≤ rk l := rk_nonneg_of_mem hrk h1
  have hdeg : 0 ≤ (m.degree : ℤ) := Nat.cast_nonneg _
  by_cases h : (l, m) = 0
  · have hl : l = 0 := congrArg Prod.fst h
    have hm : m = 0 := congrArg Prod.snd h
    have hk : k ≠ 0 := by
      intro hk0
      exact hx0 (Prod.ext (Prod.ext hl hk0) hm)
    have hk' : 0 ≤ k := by
      have h3 : -((C : ℤ) * (rk 0 + ((0 : J →₀ ℕ).degree : ℤ))) ≤ k := by
        simpa [hl, hm] using h2
      simpa using h3
    have hk0 : 0 < k := lt_of_le_of_ne hk' (Ne.symm hk)
    simpa [linearRank_apply, hl, hm] using hk0
  · have hN : 1 ≤ rk l + (m.degree : ℤ) := by
      rcases eq_or_ne m 0 with hm | hm
      · have hl : l ≠ 0 := fun h0 => h (Prod.ext h0 hm)
        have := hrk l h1 hl
        simp [hm]
        omega
      · have h4 : 1 ≤ (m.degree : ℤ) := by
          have h5 : 0 < m.degree := degree_pos hm
          omega
        omega
    have h4 : (C : ℤ) * (rk l + (m.degree : ℤ)) + k ≥ 0 := by linarith
    have heq : linearRank rk C ((l, k), m) =
        (C : ℤ) * (rk l + (m.degree : ℤ)) + k + (rk l + (m.degree : ℤ)) := by
      rw [linearRank_apply]
      ring
    rw [heq]
    linarith

/-- Only finitely many linear-cone exponents lie below a given one. -/
theorem linearCone_finite {Eff : AddSubmonoid P} {rk : P →+ ℤ}
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) (hEff : ∀ n : ℤ, {l | l ∈ Eff ∧ rk l ≤ n}.Finite)
    (C : ℕ) :
    ∀ x ∈ linearCone Eff rk C, {fs : List ((P × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ linearCone Eff rk C ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  refine finite_decompositions _ (linearRank rk C) (fun x hx hx0 =>
    linearRank_pos hrk hx hx0) fun x _ => ?_
  have h1 : ((({l | l ∈ Eff ∧ rk l ≤ rk x.1.1} ×ˢ
      Set.Icc (-((C : ℤ) * (rk x.1.1 + (x.2.degree : ℤ))))
        (x.1.2 + (C : ℤ) * (rk x.1.1 + (x.2.degree : ℤ)))) ×ˢ Set.Iic x.2 :
        Set ((P × ℤ) × (J →₀ ℕ)))).Finite :=
    Set.Finite.prod (Set.Finite.prod (hEff _) (Set.finite_Icc _ _)) (finsupp_le_finite_heat x.2)
  refine h1.subset ?_
  rintro y ⟨hy, y', hy', rfl⟩
  obtain ⟨⟨l₁, k₁⟩, m₁⟩ := y
  obtain ⟨⟨l₂, k₂⟩, m₂⟩ := y'
  obtain ⟨hy1, hy2⟩ := (mem_linearCone Eff rk C ((l₁, k₁), m₁)).mp hy
  obtain ⟨hy1', hy2'⟩ := (mem_linearCone Eff rk C ((l₂, k₂), m₂)).mp hy'
  have hrk₂ : 0 ≤ rk l₂ := rk_nonneg_of_mem hrk hy1'
  have hrk'₁ : 0 ≤ rk l₁ := rk_nonneg_of_mem hrk hy1
  have hC : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg C
  have hN₁ : rk l₁ ≤ rk (l₁ + l₂) := by rw [map_add]; omega
  have hdeg₁ : (m₁.degree : ℤ) ≤ ((m₁ + m₂).degree : ℤ) := by
    have hsub : m₁ + (m₁ + m₂ - m₁) = m₁ + m₂ := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    have h := congrArg Finsupp.degree hsub
    rw [map_add] at h
    omega
  refine ⟨⟨⟨hy1, ?_⟩, ⟨?_, ?_⟩⟩, fun j => Nat.le_add_right (m₁ j) (m₂ j)⟩
  · show rk l₁ ≤ rk (l₁ + l₂)
    rw [map_add]
    omega
  · show -((C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ))) ≤ k₁
    have hdegs : rk l₁ + (m₁.degree : ℤ) ≤
        rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ) := by
      have hdegm : ((m₁ + m₂).degree : ℤ) = (m₁.degree : ℤ) + (m₂.degree : ℤ) := by
        rw [map_add]
        push_cast
        ring
      have hm₂ : 0 ≤ (m₂.degree : ℤ) := Nat.cast_nonneg _
      omega
    have hprod : (C : ℤ) * (rk l₁ + (m₁.degree : ℤ)) ≤
        (C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ)) :=
      mul_le_mul_of_nonneg_left hdegs hC
    linarith [hy2, hprod]
  · show k₁ ≤ k₁ + k₂ + (C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ))
    have h4 : -((C : ℤ) * (rk l₂ + (m₂.degree : ℤ))) ≤ k₂ := hy2'
    have hrl : rk l₂ ≤ rk (l₁ + l₂) := by rw [map_add]; omega
    have hdegs : rk l₂ + (m₂.degree : ℤ) ≤
        rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ) := by
      have hdegm : ((m₁ + m₂).degree : ℤ) = (m₁.degree : ℤ) + (m₂.degree : ℤ) := by
        rw [map_add]
        push_cast
        ring
      have hm₁ : 0 ≤ (m₁.degree : ℤ) := Nat.cast_nonneg _
      omega
    have hprod : (C : ℤ) * (rk l₂ + (m₂.degree : ℤ)) ≤
        (C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ)) :=
      mul_le_mul_of_nonneg_left hdegs hC
    linarith [h4, hprod]

/-- The marked linear cone: a linear-cone exponent with a nonnegative integer mark. -/
def linearMarkedCone (Eff : AddSubmonoid P) (rk : P →+ ℤ) (C : ℕ) :
    AddSubmonoid (((P × ℤ) × ℤ) × (J →₀ ℕ)) where
  carrier := {x | x.1.1.1 ∈ Eff ∧
    -((C : ℤ) * (rk x.1.1.1 + (x.2.degree : ℤ))) ≤ x.1.1.2 ∧ 0 ≤ x.1.2}
  zero_mem' := ⟨Eff.zero_mem, by simp, le_refl 0⟩
  add_mem' := by
    rintro ⟨⟨⟨l₁, k₁⟩, s₁⟩, m₁⟩ ⟨⟨⟨l₂, k₂⟩, s₂⟩, m₂⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨Eff.add_mem h1 h4, ?_, ?_⟩
    · show -((C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ))) ≤ k₁ + k₂
      rw [map_add, map_add]
      push_cast
      nlinarith [h2, h5]
    · exact add_nonneg h3 h6

omit [LinearOrder J] in
theorem mem_linearMarkedCone (Eff : AddSubmonoid P) (rk : P →+ ℤ) (C : ℕ)
    (x : ((P × ℤ) × ℤ) × (J →₀ ℕ)) :
    x ∈ linearMarkedCone Eff rk C ↔ x.1.1.1 ∈ Eff ∧
      -((C : ℤ) * (rk x.1.1.1 + (x.2.degree : ℤ))) ≤ x.1.1.2 ∧ 0 ≤ x.1.2 := Iff.rfl

/-- The rank of a marked linear-cone exponent: the linear rank of the unmarked part plus the
mark. -/
def linearMarkedRank (rk : P →+ ℤ) (C : ℕ) : (((P × ℤ) × ℤ) × (J →₀ ℕ)) →+ ℤ where
  toFun x := (C + 1 : ℤ) * (rk x.1.1.1 + (x.2.degree : ℤ)) + x.1.1.2 + x.1.2
  map_zero' := by simp
  map_add' a b := by
    show (C + 1 : ℤ) * (rk (a.1.1.1 + b.1.1.1) + ((a.2 + b.2).degree : ℤ)) +
      (a.1.1.2 + b.1.1.2) + (a.1.2 + b.1.2) = _
    rw [map_add, map_add]
    push_cast
    ring

omit [LinearOrder J] in
theorem linearMarkedRank_apply (rk : P →+ ℤ) (C : ℕ) (x : ((P × ℤ) × ℤ) × (J →₀ ℕ)) :
    linearMarkedRank rk C x =
      (C + 1 : ℤ) * (rk x.1.1.1 + (x.2.degree : ℤ)) + x.1.1.2 + x.1.2 := by rfl

omit [LinearOrder J] in
theorem linearMarkedRank_pos {Eff : AddSubmonoid P} {rk : P →+ ℤ}
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) {C : ℕ} {x : ((P × ℤ) × ℤ) × (J →₀ ℕ)}
    (hx : x ∈ linearMarkedCone Eff rk C) (hx0 : x ≠ 0) : 0 < linearMarkedRank rk C x := by
  obtain ⟨⟨⟨l, k⟩, s⟩, m⟩ := x
  obtain ⟨h1, h2, h3⟩ := (mem_linearMarkedCone Eff rk C (((l, k), s), m)).mp hx
  have hrk' : 0 ≤ rk l := rk_nonneg_of_mem hrk h1
  have hdeg : 0 ≤ (m.degree : ℤ) := Nat.cast_nonneg _
  by_cases hN : 1 ≤ rk l + (m.degree : ℤ)
  · have heq : linearMarkedRank rk C (((l, k), s), m) =
        (C : ℤ) * (rk l + (m.degree : ℤ)) + k + (rk l + (m.degree : ℤ)) + s := by
      rw [linearMarkedRank_apply]
      ring
    have h4 : (0 : ℤ) ≤ (C : ℤ) * (rk l + (m.degree : ℤ)) + k := by linarith [h2]
    rw [heq]
    linarith
  · rw [not_le] at hN
    have hl0 : rk l = 0 := by
      have hm0' : 0 ≤ (m.degree : ℤ) := Nat.cast_nonneg _
      omega
    have hm0 : (m.degree : ℤ) = 0 := by omega
    have hm : m = 0 := by
      have h5 : m.degree = 0 := by exact_mod_cast hm0
      exact (Finsupp.degree_eq_zero_iff _).mp h5
    have hl : l = 0 := by
      by_contra hl0'
      have h6 := hrk l h1 hl0'
      omega
    have hk0 : (0 : ℤ) ≤ k := by
      have h2' := h2
      rw [hl0, hm0] at h2'
      simpa using h2'
    have hne : k ≠ 0 ∨ s ≠ 0 := by
      by_contra hc
      have hc' := not_or.mp hc
      have hk00 : k = 0 := not_not.mp hc'.1
      have hs00 : s = 0 := not_not.mp hc'.2
      exact hx0 (Prod.ext (Prod.ext (Prod.ext hl hk00) hs00) hm)
    have hsum : 0 < k + s := by
      rcases hne with h | h
      · have h7 : 0 < k := lt_of_le_of_ne hk0 (Ne.symm h)
        linarith [h3]
      · have h7 : 0 < s := lt_of_le_of_ne h3 (Ne.symm h)
        linarith [hk0]
    have heq : linearMarkedRank rk C (((0, k), s), (0 : J →₀ ℕ)) = k + s := by
      rw [linearMarkedRank_apply]
      simp
    subst hl
    subst hm
    rw [heq]
    exact hsum

omit [LinearOrder J] in
theorem linearMarkedCone_finite {Eff : AddSubmonoid P} {rk : P →+ ℤ}
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) (hEff : ∀ n : ℤ, {l | l ∈ Eff ∧ rk l ≤ n}.Finite)
    (C : ℕ) :
    ∀ x ∈ linearMarkedCone Eff rk C, {fs : List (((P × ℤ) × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ linearMarkedCone Eff rk C ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  refine finite_decompositions _ (linearMarkedRank rk C) (fun x hx hx0 =>
    linearMarkedRank_pos hrk hx hx0) fun x _ => ?_
  have h1 : (((({l | l ∈ Eff ∧ rk l ≤ rk x.1.1.1} ×ˢ
      Set.Icc (-((C : ℤ) * (rk x.1.1.1 + (x.2.degree : ℤ))))
        (x.1.1.2 + (C : ℤ) * (rk x.1.1.1 + (x.2.degree : ℤ)))) ×ˢ Set.Icc 0 x.1.2) ×ˢ
        Set.Iic x.2 : Set (((P × ℤ) × ℤ) × (J →₀ ℕ)))).Finite :=
    Set.Finite.prod
      (Set.Finite.prod
        (Set.Finite.prod (hEff _) (Set.finite_Icc _ _)) (Set.finite_Icc _ _))
      (finsupp_le_finite_heat x.2)
  refine h1.subset ?_
  rintro y ⟨hy, y', hy', rfl⟩
  obtain ⟨⟨⟨l₁, k₁⟩, s₁⟩, m₁⟩ := y
  obtain ⟨⟨⟨l₂, k₂⟩, s₂⟩, m₂⟩ := y'
  obtain ⟨hy1, hy2, hy3⟩ := (mem_linearMarkedCone Eff rk C (((l₁, k₁), s₁), m₁)).mp hy
  obtain ⟨hy1', hy2', hy3'⟩ := (mem_linearMarkedCone Eff rk C (((l₂, k₂), s₂), m₂)).mp hy'
  have hrk₂ : 0 ≤ rk l₂ := rk_nonneg_of_mem hrk hy1'
  have hrk'₁ : 0 ≤ rk l₁ := rk_nonneg_of_mem hrk hy1
  have hC : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg C
  have hN₁ : rk l₁ ≤ rk (l₁ + l₂) := by rw [map_add]; omega
  have hdeg₁ : (m₁.degree : ℤ) ≤ ((m₁ + m₂).degree : ℤ) := by
    have hsub : m₁ + (m₁ + m₂ - m₁) = m₁ + m₂ := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    have h := congrArg Finsupp.degree hsub
    rw [map_add] at h
    omega
  refine ⟨⟨⟨⟨hy1, ?_⟩, ⟨?_, ?_⟩⟩, ⟨hy3, le_add_of_nonneg_right hy3'⟩⟩,
    fun j => Nat.le_add_right (m₁ j) (m₂ j)⟩
  · show rk l₁ ≤ rk (l₁ + l₂)
    rw [map_add]
    omega
  · show -((C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ))) ≤ k₁
    have hdegs : rk l₁ + (m₁.degree : ℤ) ≤
        rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ) := by
      have hdegm : ((m₁ + m₂).degree : ℤ) = (m₁.degree : ℤ) + (m₂.degree : ℤ) := by
        rw [map_add]
        push_cast
        ring
      have hm₂ : 0 ≤ (m₂.degree : ℤ) := Nat.cast_nonneg _
      omega
    have hprod : (C : ℤ) * (rk l₁ + (m₁.degree : ℤ)) ≤
        (C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ)) :=
      mul_le_mul_of_nonneg_left hdegs hC
    linarith [hy2, hprod]
  · show k₁ ≤ k₁ + k₂ + (C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ))
    have h4 : -((C : ℤ) * (rk l₂ + (m₂.degree : ℤ))) ≤ k₂ := hy2'
    have hrl : rk l₂ ≤ rk (l₁ + l₂) := by rw [map_add]; omega
    have hdegs : rk l₂ + (m₂.degree : ℤ) ≤
        rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ) := by
      have hdegm : ((m₁ + m₂).degree : ℤ) = (m₁.degree : ℤ) + (m₂.degree : ℤ) := by
        rw [map_add]
        push_cast
        ring
      have hm₁ : 0 ≤ (m₁.degree : ℤ) := Nat.cast_nonneg _
      omega
    have hprod : (C : ℤ) * (rk l₂ + (m₂.degree : ℤ)) ≤
        (C : ℤ) * (rk (l₁ + l₂) + ((m₁ + m₂).degree : ℤ)) :=
      mul_le_mul_of_nonneg_left hdegs hC
    linarith [h4, hprod]

/-- The unmarked exponent marked by zero. -/
def unmarkToMark : (P × ℤ) × (J →₀ ℕ) →+ ((P × ℤ) × ℤ) × (J →₀ ℕ) where
  toFun x := ((x.1, (0 : ℤ)), x.2)
  map_zero' := by rfl
  map_add' a b := by rfl

/-- Forgetting the mark. -/
def markToUnmark : (((P × ℤ) × ℤ) × (J →₀ ℕ)) →+ (P × ℤ) × (J →₀ ℕ) where
  toFun x := (x.1.1, x.2)
  map_zero' := by rfl
  map_add' a b := by rfl

omit [LinearOrder J] in
theorem unmarkToMark_apply (x : (P × ℤ) × (J →₀ ℕ)) :
    unmarkToMark x = ((x.1, (0 : ℤ)), x.2) := by rfl

omit [LinearOrder J] in
theorem markToUnmark_apply (x : ((P × ℤ) × ℤ) × (J →₀ ℕ)) :
    markToUnmark x = (x.1.1, x.2) := by rfl

omit [LinearOrder J] in
theorem markToUnmark_unmarkToMark (x : (P × ℤ) × (J →₀ ℕ)) :
    markToUnmark (unmarkToMark x) = x := by rfl

omit [LinearOrder J] in
theorem unmarkToMark_injective : Function.Injective (unmarkToMark (P := P) (J := J)) := by
  rintro ⟨⟨l₁, k₁⟩, m₁⟩ ⟨⟨l₂, k₂⟩, m₂⟩ h
  rw [unmarkToMark_apply, unmarkToMark_apply] at h
  obtain ⟨h1, hm⟩ := Prod.ext_iff.mp h
  obtain ⟨h2, -⟩ := Prod.ext_iff.mp h1
  obtain ⟨hl, hk⟩ := Prod.ext_iff.mp h2
  exact Prod.ext (Prod.ext hl hk) hm

/-- The cast of an `ℕ` mark to `ℤ`. -/
def natMarkToIntMark : (P × ℤ) × ℕ →+ (P × ℤ) × ℤ where
  toFun x := (x.1, (x.2 : ℤ))
  map_zero' := Prod.ext rfl (by simp)
  map_add' a b := Prod.ext rfl (by simp [Nat.cast_add])

theorem natMarkToIntMark_apply (x : (P × ℤ) × ℕ) :
    natMarkToIntMark x = (x.1, (x.2 : ℤ)) := by rfl

theorem natMarkToIntMark_injective : Function.Injective (natMarkToIntMark (P := P)) := by
  rintro ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ h
  simp only [natMarkToIntMark, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Nat.cast_injective h.2)

omit [LinearOrder J] in
theorem unmarkToMark_mem_linearMarkedCone (Eff : AddSubmonoid P) (rk : P →+ ℤ) (C : ℕ)
    (x : (P × ℤ) × (J →₀ ℕ)) :
    unmarkToMark x ∈ linearMarkedCone Eff rk C ↔ x ∈ linearCone Eff rk C :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, le_refl 0⟩⟩

end HodgeAtoms
