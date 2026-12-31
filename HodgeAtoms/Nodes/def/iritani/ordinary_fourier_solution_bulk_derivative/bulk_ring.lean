module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.twist_series
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public noncomputable section

open scoped Classical

namespace HodgeAtoms

section

variable {L J : Type*} [AddCommGroup L] [LinearOrder J]

/-- The exponent of a graded element after moving the grade into the bulk variables. -/
def bulkTotal (c : J →₀ ℕ) : (L × ℕ) × (J →₀ ℕ) →+ L × (J →₀ ℕ) where
  toFun s := (s.1.1, s.2 + s.1.2 • c)
  map_zero' := by simp
  map_add' s t := by
    refine Prod.ext rfl ?_
    show s.2 + t.2 + (s.1.2 + t.1.2) • c = s.2 + s.1.2 • c + (t.2 + t.1.2 • c)
    rw [add_smul]
    abel

theorem bulkTotal_apply (c : J →₀ ℕ) (s : (L × ℕ) × (J →₀ ℕ)) :
    bulkTotal c s = (s.1.1, s.2 + s.1.2 • c) := by
  rfl

theorem bulkTwist_anti_finite (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (c : J →₀ ℕ) (s : (L × ℕ) × (J →₀ ℕ)) :
    {p : ((L × ℕ) × (J →₀ ℕ)) × ((L × ℕ) × (J →₀ ℕ)) |
      p.1 ∈ A.comap (bulkTotal c) ∧ p.2 ∈ A.comap (bulkTotal c) ∧ p.1 + p.2 = s}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p =>
    ((bulkTotal c p.1, bulkTotal c p.2), (p.1.1.2, p.2.1.2))) ?_ ?_
  · refine ((bulkPairFinite A hA (bulkTotal c s)).prod
      ((Set.finite_Iic s.1.2).prod (Set.finite_Iic s.1.2))).subset ?_
    rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    have h4 : p.1.1.2 + p.2.1.2 = s.1.2 := congrArg (fun q => q.1.2) h3
    refine ⟨⟨?_, h1, h2⟩, ?_, ?_⟩
    · show bulkTotal c p.1 + bulkTotal c p.2 = bulkTotal c s
      rw [← map_add, h3]
    · exact h4 ▸ Nat.le_add_right _ _
    · exact h4 ▸ Nat.le_add_left _ _
  · have key : ∀ p q : (L × ℕ) × (J →₀ ℕ), bulkTotal c p = bulkTotal c q → p.1.2 = q.1.2 →
        p = q := by
      rintro ⟨⟨a, n⟩, m⟩ ⟨⟨a', n'⟩, m'⟩ h h'
      dsimp only at h'
      subst h'
      have h1 : a = a' := congrArg Prod.fst h
      have h2 : m + n • c = m' + n • c := congrArg Prod.snd h
      rw [h1, add_right_cancel h2]
    rintro p - q - h
    have h1 : (bulkTotal c p.1, bulkTotal c p.2) = (bulkTotal c q.1, bulkTotal c q.2) :=
      congrArg Prod.fst h
    have h2 : (p.1.1.2, p.2.1.2) = (q.1.1.2, q.2.1.2) := congrArg Prod.snd h
    exact Prod.ext (key p.1 q.1 (Prod.ext_iff.mp h1).1 (Prod.ext_iff.mp h2).1)
      (key p.2 q.2 (Prod.ext_iff.mp h1).2 (Prod.ext_iff.mp h2).2)

/-- The signed convolution ring of families supported in `A`, with an extra grade: a series of
grade `n` is supported where adding `n` times the shift `c` leads into `A`. -/
def bulkTwist (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (c : J →₀ ℕ) : TwistData ((L × ℕ) × (J →₀ ℕ)) where
  K := A.comap (bulkTotal c)
  anti s := (bulkTwist_anti_finite A hA c s).toFinset
  mem_anti s p := Set.Finite.mem_toFinset _
  good s := ∀ j, Odd (θ j) → s.2 j ≤ 1
  good_zero j _ := Nat.zero_le _
  good_left a b h j hj := le_trans (Nat.le_add_right _ _) (h j hj)
  sgn p q := (-1 : ℂ) ^ bulkCrossExp θ p.2 q.2
  sgn_add_left a b d := by
    show (-1 : ℂ) ^ bulkCrossExp θ (a.2 + b.2) d.2 = _
    rw [bulkCrossExp_add_left, pow_add]
  sgn_add_right a b d := by
    show (-1 : ℂ) ^ bulkCrossExp θ a.2 (b.2 + d.2) = _
    rw [bulkCrossExp_add_right, pow_add]
  sgn_zero_left d := by
    show (-1 : ℂ) ^ bulkCrossExp θ 0 d.2 = 1
    rw [bulkCrossExp_def, Finsupp.sum_zero_index, pow_zero]
  sgn_zero_right d := by
    show (-1 : ℂ) ^ bulkCrossExp θ d.2 0 = 1
    rw [bulkCrossExp_def]
    simp

variable (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (c : J →₀ ℕ)

theorem bulkTwist_mem_K (s : (L × ℕ) × (J →₀ ℕ)) :
    s ∈ (bulkTwist θ A hA c).K ↔ (s.1.1, s.2 + s.1.2 • c) ∈ A := by
  rfl

theorem bulkTwist_good (s : (L × ℕ) × (J →₀ ℕ)) :
    (bulkTwist θ A hA c).good s ↔ ∀ j, Odd (θ j) → s.2 j ≤ 1 := by
  rfl

theorem bulkTwist_sgn (p q : (L × ℕ) × (J →₀ ℕ)) :
    (bulkTwist θ A hA c).sgn p q = (-1 : ℂ) ^ bulkCrossExp θ p.2 q.2 := by
  rfl

/-- A family as a series of grade `n`. -/
def bulkLift (n : ℕ) (F : L × (J →₀ ℕ) → ℂ) : TwistSeries (bulkTwist θ A hA c) where
  coeff s := if s.1.2 = n ∧ s ∈ (bulkTwist θ A hA c).K ∧ (bulkTwist θ A hA c).good s then
    F (s.1.1, s.2) else 0
  coeff_eq_zero s h := if_neg fun h' => h h'.2

theorem bulkLift_coeff (n : ℕ) (F : L × (J →₀ ℕ) → ℂ) (s : (L × ℕ) × (J →₀ ℕ)) :
    (bulkLift θ A hA c n F).coeff s =
      if s.1.2 = n ∧ s ∈ (bulkTwist θ A hA c).K ∧ (bulkTwist θ A hA c).good s then
        F (s.1.1, s.2) else 0 := by
  rfl

/-- At an admissible element of grade `n` the coefficient of a lifted family is its value. -/
theorem bulkLift_coeff_eq (n : ℕ) (F : L × (J →₀ ℕ) → ℂ)
    (hF : ∀ x, (x.1, x.2 + n • c) ∉ A → F x = 0) (l : L) (m : J →₀ ℕ)
    (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    (bulkLift θ A hA c n F).coeff ((l, n), m) = F (l, m) := by
  rw [bulkLift_coeff]
  by_cases h : (l, m + n • c) ∈ A
  · exact if_pos ⟨rfl, h, hm⟩
  · rw [if_neg fun h' => h h'.2.1, hF (l, m) h]

theorem bulkLift_add (n : ℕ) (F G : L × (J →₀ ℕ) → ℂ) :
    bulkLift θ A hA c n (fun x => F x + G x) =
      bulkLift θ A hA c n F + bulkLift θ A hA c n G := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_add, bulkLift_coeff, bulkLift_coeff, bulkLift_coeff]
  by_cases h : s.1.2 = n
  · rw [if_pos ⟨h, hK, hg⟩, if_pos ⟨h, hK, hg⟩, if_pos ⟨h, hK, hg⟩]
  · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1, if_neg fun h' => h h'.1, add_zero]

theorem bulkLift_smul (n : ℕ) (a : ℂ) (F : L × (J →₀ ℕ) → ℂ) :
    bulkLift θ A hA c n (fun x => a * F x) = a • bulkLift θ A hA c n F := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_smul, bulkLift_coeff, bulkLift_coeff]
  by_cases h : s.1.2 = n
  · rw [if_pos ⟨h, hK, hg⟩, if_pos ⟨h, hK, hg⟩]
  · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1, mul_zero]

theorem bulkLift_zero (n : ℕ) : bulkLift θ A hA c n (fun _ => 0) = 0 := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_zero, bulkLift_coeff, ite_self]

theorem bulkLift_one : bulkLift θ A hA c 0 (fun s => if s = 0 then 1 else 0) = 1 := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_one, bulkLift_coeff]
  obtain ⟨⟨l, n⟩, m⟩ := s
  by_cases h : ((l, n), m) = (0 : (L × ℕ) × (J →₀ ℕ))
  · have h1 : l = 0 := congrArg (fun q => q.1.1) h
    have h2 : n = 0 := congrArg (fun q => q.1.2) h
    have h3 : m = 0 := congrArg (fun q => q.2) h
    subst h1 h2 h3
    exact (if_pos ⟨rfl, hK, hg⟩).trans ((if_pos rfl).trans (if_pos rfl).symm)
  · rw [if_neg h]
    by_cases hn : n = 0
    · subst hn
      rw [if_pos ⟨rfl, hK, hg⟩]
      refine if_neg fun h0 => h ?_
      have h1 : l = 0 := congrArg Prod.fst h0
      have h3 : m = 0 := congrArg Prod.snd h0
      rw [h1, h3]
      rfl
    · exact if_neg fun h' => hn h'.1

/-- The product of lifted families is the lift of their signed product. -/
theorem bulkLift_mul (n₁ n₂ : ℕ) (F G : L × (J →₀ ℕ) → ℂ)
    (hF : ∀ x, (x.1, x.2 + n₁ • c) ∉ A → F x = 0)
    (hG : ∀ x, (x.1, x.2 + n₂ • c) ∉ A → G x = 0) :
    bulkLift θ A hA c n₁ F * bulkLift θ A hA c n₂ G =
      bulkLift θ A hA c (n₁ + n₂) (bulkFamilyProd θ F G) := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_mul _ _ ⟨hK, hg⟩, bulkLift_coeff]
  by_cases hn : s.1.2 = n₁ + n₂
  swap
  · rw [if_neg fun h' => hn h'.1]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨-, -, h3⟩ := ((bulkTwist θ A hA c).mem_anti _ _).mp hp
    have h4 : p.1.1.2 + p.2.1.2 = s.1.2 := congrArg (fun q => q.1.2) h3
    rw [bulkLift_coeff, bulkLift_coeff]
    by_cases h1 : p.1.1.2 = n₁
    · have h2 : p.2.1.2 ≠ n₂ := fun h2 => hn (by rw [← h4, h1, h2])
      rw [if_neg (c := p.2.1.2 = n₂ ∧ _) (fun h' => h2 h'.1), mul_zero]
    · rw [if_neg (fun h' => h1 h'.1), mul_zero, zero_mul]
  rw [if_pos ⟨hn, hK, hg⟩, bulkFamilyProd_def]
  let π : ((L × ℕ) × (J →₀ ℕ)) × ((L × ℕ) × (J →₀ ℕ)) → (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) :=
    fun p => ((p.1.1.1, p.1.2), (p.2.1.1, p.2.2))
  let Bset := ((bulkTwist θ A hA c).anti s).filter fun p => p.1.1.2 = n₁ ∧ p.2.1.2 = n₂
  have hinj : Set.InjOn π Bset := by
    rintro ⟨⟨⟨a, i⟩, u⟩, ⟨⟨b, j⟩, w⟩⟩ hp ⟨⟨⟨a', i'⟩, u'⟩, ⟨⟨b', j'⟩, w'⟩⟩ hq h
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hq).2
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    have e1 : a = a' := congrArg (fun q => q.1.1) h
    have e2 : u = u' := congrArg (fun q => q.1.2) h
    have e3 : b = b' := congrArg (fun q => q.2.1) h
    have e4 : w = w' := congrArg (fun q => q.2.2) h
    rw [e1, e2, e3, e4]
  have hsupp : (Function.support fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
      if p.1 + p.2 = (s.1.1, s.2) then (bulkProdSign θ p.1 p.2 : ℂ) * F p.1 * G p.2 else 0) ⊆
      (Bset.image π : Finset _) := by
    rintro ⟨⟨a, u⟩, ⟨b, w⟩⟩ hp
    have h0 : (a, u) + (b, w) = (s.1.1, s.2) := by
      by_contra h0
      exact hp (if_neg h0)
    have hp' : (bulkProdSign θ (a, u) (b, w) : ℂ) * F (a, u) * G (b, w) ≠ 0 := by
      intro h1
      exact hp ((if_pos h0).trans h1)
    have hFa : (a, u + n₁ • c) ∈ A := by
      by_contra h1
      exact hp' (by rw [hF (a, u) h1, mul_zero, zero_mul])
    have hGb : (b, w + n₂ • c) ∈ A := by
      by_contra h1
      exact hp' (by rw [hG (b, w) h1, mul_zero])
    rw [Finset.coe_image]
    refine ⟨(((a, n₁), u), ((b, n₂), w)), ?_, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, rfl, rfl⟩)
    refine ((bulkTwist θ A hA c).mem_anti _ _).mpr ⟨hFa, hGb, ?_⟩
    have e1 : a + b = s.1.1 := congrArg Prod.fst h0
    have e2 : u + w = s.2 := congrArg Prod.snd h0
    exact Prod.ext (Prod.ext e1 hn.symm) e2
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image hinj]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.mp hp
    rw [bulkLift_coeff, bulkLift_coeff]
    by_cases h1 : p.1.1.2 = n₁
    · have h2 : p.2.1.2 ≠ n₂ := fun h2 => hp2 (Finset.mem_filter.mpr ⟨hp1, h1, h2⟩)
      rw [if_neg (c := p.2.1.2 = n₂ ∧ _) (fun h' => h2 h'.1), mul_zero]
    · rw [if_neg (fun h' => h1 h'.1), mul_zero, zero_mul]
  · intro p hp
    obtain ⟨hp1, h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hK1, hK2, h3⟩ := ((bulkTwist θ A hA c).mem_anti _ _).mp hp1
    have hg' : (bulkTwist θ A hA c).good (p.1 + p.2) := h3.symm ▸ hg
    have e0 : (p.1.1.1, p.1.2) + (p.2.1.1, p.2.2) = (s.1.1, s.2) :=
      Prod.ext (congrArg (fun q => q.1.1) h3) (congrArg (fun q => q.2) h3)
    show (if (p.1.1.1, p.1.2) + (p.2.1.1, p.2.2) = (s.1.1, s.2) then _ else 0) = _
    rw [if_pos e0, bulkLift_coeff, bulkLift_coeff,
      if_pos ⟨h1, hK1, (bulkTwist θ A hA c).good_left _ _ hg'⟩,
      if_pos ⟨h2, hK2, TwistSeries.good_right hg'⟩, bulkTwist_sgn, bulkProdSign_eq]
    push_cast
    rfl

/-- The signed product of families supported in the shifts of `A` is supported in the shift by the
sum. -/
theorem bulkFamilyProd_support (n₁ n₂ : ℕ) (F G : L × (J →₀ ℕ) → ℂ)
    (hF : ∀ x, (x.1, x.2 + n₁ • c) ∉ A → F x = 0)
    (hG : ∀ x, (x.1, x.2 + n₂ • c) ∉ A → G x = 0) (x : L × (J →₀ ℕ))
    (hx : (x.1, x.2 + (n₁ + n₂) • c) ∉ A) : bulkFamilyProd θ F G x = 0 := by
  rw [bulkFamilyProd_def]
  refine (finsum_congr fun p => ?_).trans finsum_zero
  by_cases h0 : p.1 + p.2 = x
  swap
  · exact if_neg h0
  rw [if_pos h0]
  by_cases h1 : (p.1.1, p.1.2 + n₁ • c) ∈ A
  swap
  · rw [hF _ h1, mul_zero, zero_mul]
  by_cases h2 : (p.2.1, p.2.2 + n₂ • c) ∈ A
  swap
  · rw [hG _ h2, mul_zero]
  refine absurd ?_ hx
  have h3 := A.add_mem h1 h2
  have h4 : (p.1.1, p.1.2 + n₁ • c) + (p.2.1, p.2.2 + n₂ • c) =
      (x.1, x.2 + (n₁ + n₂) • c) := by
    rw [← h0]
    refine Prod.ext rfl ?_
    show p.1.2 + n₁ • c + (p.2.2 + n₂ • c) = p.1.2 + p.2.2 + (n₁ + n₂) • c
    rw [add_smul]
    abel
  rwa [h4] at h3

/-- The product of a list of lifted families is the lift of their signed product. -/
theorem bulkLift_prodList (Fs : List (L × (J →₀ ℕ) → ℂ))
    (hFs : ∀ F ∈ Fs, ∀ x, x ∉ A → F x = 0) :
    (Fs.map (bulkLift θ A hA c 0)).prod = bulkLift θ A hA c 0 (bulkFamilyProdList θ Fs) := by
  induction Fs with
  | nil => rw [List.map_nil, List.prod_nil, bulkFamilyProdList_nil, bulkLift_one]
  | cons F Fs ih =>
    have hz : ∀ (G : L × (J →₀ ℕ) → ℂ), (∀ x, x ∉ A → G x = 0) →
        ∀ x : L × (J →₀ ℕ), (x.1, x.2 + 0 • c) ∉ A → G x = 0 := by
      intro G hG x hx
      rw [zero_smul, add_zero] at hx
      exact hG x hx
    have hFs' : ∀ F' ∈ Fs, ∀ x, x ∉ A → F' x = 0 := fun F' h =>
      hFs F' (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.prod_cons, ih hFs', bulkFamilyProdList_cons,
      bulkLift_mul θ A hA c 0 0 _ _ (hz _ (hFs F List.mem_cons_self))
        (hz _ (bulkFamilyProdList_support θ A Fs hFs'))]

/-- Series whose supports have fixed parities commute with the Koszul sign. -/
theorem bulkSeries_mul_comm (f g : TwistSeries (bulkTwist θ A hA c)) (p q : ℤ)
    (hf : ∀ s, f.coeff s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd p))
    (hg : ∀ s, g.coeff s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd q)) :
    f * g = (if Odd p ∧ Odd q then (-1 : ℂ) else 1) • (g * f) := by
  refine TwistSeries.mul_eq_smul_mul f g _ fun s t hs ht hgood => ?_
  rw [bulkTwist_sgn, bulkTwist_sgn]
  have hzero : ((s.2.sum fun j n => if Odd (θ j) then n * (t.2 j) else 0) : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : Odd (θ j)
    · have h1 : s.2 j + t.2 j ≤ 1 := hgood j hj
      show (if Odd (θ j) then s.2 j * t.2 j else 0) = 0
      rw [if_pos hj]
      rcases Nat.eq_zero_or_pos (s.2 j) with h | h
      · rw [h, zero_mul]
      · rw [show t.2 j = 0 by omega, mul_zero]
    · exact if_neg hj
  have hcast := bulkCrossExp_cast_add θ s.2 t.2
  rw [hzero, Nat.cast_zero, add_zero] at hcast
  have hsplit : (-1 : ℂ) ^ bulkCrossExp θ s.2 t.2 =
      (-1 : ℂ) ^ (bulkOddExp θ s.2 * bulkOddExp θ t.2) * (-1 : ℂ) ^ bulkCrossExp θ t.2 s.2 := by
    rw [← pow_add]
    refine bulkNegOnePow_eq_of_cast_eq ?_
    push_cast
    rw [← hcast, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [hsplit]
  congr 1
  have h1 := hf s hs
  have h2 := hg t ht
  by_cases hp : Odd p <;> by_cases hq : Odd q
  · rw [if_pos ⟨hp, hq⟩, Odd.neg_one_pow (Nat.odd_mul.mpr ⟨h1.mpr hp, h2.mpr hq⟩)]
  · rw [if_neg fun h => hq h.2, Even.neg_one_pow]
    exact Nat.even_mul.mpr (Or.inr (Nat.not_odd_iff_even.mp fun h => hq (h2.mp h)))
  · rw [if_neg fun h => hp h.1, Even.neg_one_pow]
    exact Nat.even_mul.mpr (Or.inl (Nat.not_odd_iff_even.mp fun h => hp (h1.mp h)))
  · rw [if_neg fun h => hp h.1, Even.neg_one_pow]
    exact Nat.even_mul.mpr (Or.inl (Nat.not_odd_iff_even.mp fun h => hp (h1.mp h)))

end

end HodgeAtoms
