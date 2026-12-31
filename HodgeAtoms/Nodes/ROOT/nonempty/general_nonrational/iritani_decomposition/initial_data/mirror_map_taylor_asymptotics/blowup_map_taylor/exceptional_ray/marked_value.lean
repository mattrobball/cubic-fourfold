module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section

open scoped Classical

namespace HodgeAtoms

/-- If two members of a submonoid with sum on a ray lie on the ray, then all members of a list in
the submonoid whose sum is on the ray lie on the ray. -/
theorem exists_nsmul_of_list_sum_eq_nsmul {L : Type*} [AddCommMonoid L] (C : AddSubmonoid L) (q : L)
    (hray : ∀ a ∈ C, ∀ c ∈ C, ∀ k : ℕ, a + c = k • q → ∃ i j : ℕ, a = i • q ∧ c = j • q ∧ i + j = k)
    (F : List L) (hF : ∀ y ∈ F, y ∈ C) (k : ℕ) (h : F.sum = k • q) :
    ∀ y ∈ F, ∃ i : ℕ, y = i • q := by
  induction F generalizing k with
  | nil => intro y hy; simp at hy
  | cons x F ih =>
    rw [List.sum_cons] at h
    obtain ⟨i, j, hx, hs, -⟩ := hray _ (hF x (List.mem_cons_self ..)) _
      (C.list_sum_mem fun y hy => hF y (List.mem_cons_of_mem _ hy)) k h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨i, hx⟩
    · exact ih (fun y hy => hF y (List.mem_cons_of_mem _ hy)) j hs y hy

/-- The marked sum of a solution value on a ray of exponents where the unmarked parameter vanishes
and the unmarked input is the unit. Curve classes may have exponents on the ray. At the lowest
exponent at which the marked input is nonzero only two terms remain: the marked input, and the
marked parameter at inverse loop power one. The solution `M` enters through its values at loop
power zero, at the trivial exponents, and at first order at the unit. -/
@[blueprint "ordinary_fourier_marked_ray_value"]
theorem finsum_marked_ray {A H D I L : Type*} [CommRing A] [Ring H] [Module A H] [Zero D]
    [LinearOrder I] [Fintype I] [AddCommMonoid L]
    (exponent : D → L) (character : D → A) (b : Module.Basis I A H) (u : I) (hu : b u = 1)
    (M : I → D → (I →₀ ℕ) → ℕ → H)
    (hM0 : ∀ a d m, M a d m 0 = if d = 0 ∧ m = 0 then b a else 0)
    (hM00 : ∀ a j, M a 0 0 (j + 1) = 0)
    (hM1 : ∀ i d, M u d (Finsupp.single i 1) 1 = if d = 0 then b i else 0)
    (C : AddSubmonoid L) (q : L)
    (hray : ∀ a ∈ C, ∀ c ∈ C, ∀ k : ℕ, a + c = k • q → ∃ i j : ℕ, a = i • q ∧ c = j • q ∧ i + j = k)
    (hexC : ∀ d, exponent d ∈ C) (hex0 : ∀ d, exponent d = 0 → d = 0)
    (hex00 : exponent 0 = 0) (hchar : character 0 = 1)
    (t : L → Bool → H) (v : L → Bool → Polynomial H) (k₀ : ℕ)
    (hsupp : ∀ l f, l ∉ C → t l f = 0 ∧ v l f = 0)
    (ht0 : ∀ i : ℕ, t (i • q) false = 0)
    (hv0 : ∀ i : ℕ, v (i • q) false = if i = 0 then 1 else 0)
    (h1 : ∀ i < k₀, v (i • q) true = 0)
    (z : ℤ) (hz : -1 ≤ z)
    (W : D × ℕ × I × (L × Bool) × List (I × (L × Bool)) → H)
    (hW : ∀ d k a w f F, W (d, k, a, (w, f), F) =
      if exponent d + (w + (F.map fun y : I × (L × Bool) => y.2.1).sum) ≠ k₀ • q ∨
          (f :: F.map fun y => y.2.2).count true ≠ 1 ∨ (k : ℤ) < z ∨
          ¬ (F.map Prod.fst).Pairwise (· ≤ ·) then 0
      else (character d * (b.repr ((v w f).coeff k) a *
          (F.map fun y => b.repr (t y.2.1 y.2.2) y.1).prod)) •
        M a d ((F.map Prod.fst : List I) : Multiset I).toFinsupp ((k : ℤ) - z).toNat) :
    ∑ᶠ s, W s = (if 0 ≤ z then (v (k₀ • q) true).coeff z.toNat else 0) +
      (if z = -1 then t (k₀ • q) true else 0) := by
  have hr1 : b.repr 1 = Finsupp.single u 1 := by rw [← hu, b.repr_self]
  let e₁ : I → D × ℕ × I × (L × Bool) × List (I × (L × Bool)) := fun a =>
    (0, z.toNat, a, (k₀ • q, true), [])
  let e₂ : I → D × ℕ × I × (L × Bool) × List (I × (L × Bool)) := fun a =>
    (0, 0, u, (0, false), [(a, (k₀ • q, true))])
  have hinj₁ : Function.Injective e₁ := fun _ _ h => congrArg (fun s => s.2.2.1) h
  have hinj₂ : Function.Injective e₂ := by
    intro a c h
    simp only [e₂, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at h
    exact h
  -- the shape of a nonzero term
  have hshape : ∀ s, W s ≠ 0 → (∃ a, e₁ a = s) ∨ ∃ a, e₂ a = s := by
    rintro ⟨d, k, a, ⟨w, f⟩, F⟩ hs
    rw [hW] at hs
    have hG : ¬ _ := fun h => hs (ite_eq_left h)
    rw [ite_eq_right hG] at hs
    push Not at hG
    obtain ⟨hl, hc, hkz, -⟩ := hG
    have hrne : b.repr ((v w f).coeff k) a ≠ 0 := fun h => hs (by simp [h])
    have hvne : v w f ≠ 0 := fun h => hrne (by rw [h, Polynomial.coeff_zero]; simp)
    have hfac : ∀ y ∈ F, t y.2.1 y.2.2 ≠ 0 := fun y hy h => hs (by
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, by rw [h, map_zero, Finsupp.zero_apply]⟩),
        mul_zero, mul_zero, zero_smul])
    have hMne : M a d ((F.map Prod.fst : List I) : Multiset I).toFinsupp
        ((k : ℤ) - z).toNat ≠ 0 := fun h => hs (by rw [h, smul_zero])
    have hwC : w ∈ C := by
      by_contra h
      exact hvne (hsupp _ _ h).2
    have hFC : ∀ y ∈ F.map (fun y : I × (L × Bool) => y.2.1), y ∈ C := by
      intro y hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      by_contra h
      exact hfac y' hy' (hsupp _ _ h).1
    obtain ⟨i, j, hdi, hr, hij⟩ :=
      hray _ (hexC d) _ (C.add_mem hwC (C.list_sum_mem hFC)) k₀ hl
    obtain ⟨i', j', hwi, hFs, hij'⟩ := hray _ hwC _ (C.list_sum_mem hFC) j hr
    have hFr := exists_nsmul_of_list_sum_eq_nsmul C q hray _ hFC j' hFs
    -- all factors are marked
    have hFt : ∀ y ∈ F, y.2.2 = true := by
      intro y hy
      by_contra h
      rw [Bool.not_eq_true] at h
      obtain ⟨n, hn⟩ := hFr _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
      apply hfac y hy
      rw [h, hn, ht0]
    have hcount : (F.map fun y => y.2.2).count true = F.length := by
      rw [List.count_eq_length.mpr, List.length_map]
      intro y hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      exact (hFt y' hy').symm
    cases f with
    | true =>
      left
      have hlen : F.length = 0 := by
        rw [List.count_cons_self, hcount] at hc; omega
      have hF : F = [] := List.length_eq_zero_iff.mp hlen
      subst hF
      have hi' : k₀ ≤ i' := by
        by_contra h
        apply hvne
        rw [hwi, h1 _ (not_le.mp h)]
      have hi0 : i = 0 := by omega
      have hd : d = 0 := hex0 d (by rw [hdi, hi0, zero_smul])
      subst hd
      have hw : w = k₀ • q := by simpa [hex00] using hl
      subst hw
      have hk : ((k : ℤ) - z).toNat = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
        apply hMne
        rw [hn]
        exact (congrArg (fun m => M a 0 m (n + 1)) (by simp)).trans (hM00 a n)
      have hk' : k = z.toNat := by omega
      exact ⟨a, by rw [hk']⟩
    | false =>
      right
      have hlen : F.length = 1 := by
        rw [List.count_cons_of_ne (by decide), hcount] at hc; exact hc
      obtain ⟨⟨y1, y2, y3⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hy3 : y3 = true := hFt _ (List.mem_cons_self ..)
      subst hy3
      have hi0 : i' = 0 := by
        by_contra h
        exact hvne (by rw [hwi, hv0, ite_eq_right h])
      have hw0 : w = 0 := by rw [hwi, hi0, zero_smul]
      have hv1 : v w false = 1 := by rw [hwi, hv0, ite_eq_left hi0]
      have hk : k = 0 := by
        by_contra h
        apply hrne
        rw [hv1, Polynomial.coeff_one, ite_eq_right h, map_zero, Finsupp.zero_apply]
      subst hk
      have ha : a = u := by
        by_contra h
        apply hrne
        rw [hv1, Polynomial.coeff_one_zero, hr1, Finsupp.single_eq_of_ne h]
      subst ha
      have hpow : (([(y1, (y2, true))].map Prod.fst : List I) : Multiset I).toFinsupp =
          Finsupp.single y1 1 := by simp
      rw [hpow] at hMne
      have hd : d = 0 := by
        by_contra hd
        apply hMne
        rcases (by omega : z = 0 ∨ z = -1) with rfl | rfl
        · rw [show (((0 : ℕ) : ℤ) - 0).toNat = 0 by simp, hM0, ite_eq_right fun h => hd h.1]
        · rw [show (((0 : ℕ) : ℤ) - -1).toNat = 1 by simp, hM1, ite_eq_right hd]
      subst hd
      subst hw0
      have hy : y2 = k₀ • q := by simpa [hex00] using hl
      subst hy
      exact ⟨y1, rfl⟩
  -- the two kinds of terms
  have hval₁ : ∀ a, W (e₁ a) =
      if 0 ≤ z then b.repr ((v (k₀ • q) true).coeff z.toNat) a • b a else 0 := by
    intro a
    simp only [e₁]
    rw [hW]
    have hG : ¬ (exponent 0 + (k₀ • q +
        (([] : List (I × (L × Bool))).map fun y => y.2.1).sum) ≠ k₀ • q ∨
        (true :: ([] : List (I × (L × Bool))).map fun y => y.2.2).count true ≠ 1 ∨
        ((z.toNat : ℕ) : ℤ) < z ∨
        ¬ (([] : List (I × (L × Bool))).map Prod.fst).Pairwise (· ≤ ·)) := by
      rintro (h | h | h | h)
      · exact h (by simp [hex00])
      · exact h (by simp)
      · omega
      · exact h (by simp)
    have hm : ((([] : List (I × (L × Bool))).map Prod.fst : List I) : Multiset I).toFinsupp = 0 := by
      simp
    rw [ite_eq_right hG, hchar, hm]
    by_cases h : 0 ≤ z
    · rw [ite_eq_left h, show ((z.toNat : ℤ) - z).toNat = 0 by omega, hM0,
        ite_eq_left ⟨rfl, rfl⟩]
      simp
    · rw [ite_eq_right h, show ((z.toNat : ℤ) - z).toNat = 0 + 1 by omega, hM00, smul_zero]
  have hval₂ : ∀ a : I, W (e₂ a) =
      if z = -1 then b.repr (t (k₀ • q) true) a • b a else 0 := by
    intro a
    simp only [e₂]
    rw [hW]
    by_cases hz0 : 0 < z
    · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (by simpa using hz0)))), ite_eq_right (by omega)]
    have hG : ¬ (exponent 0 + ((0 : L) +
        ([(a, (k₀ • q, true))].map fun y => y.2.1).sum) ≠ k₀ • q ∨
        (false :: [(a, (k₀ • q, true))].map fun y => y.2.2).count true ≠ 1 ∨
        ((0 : ℕ) : ℤ) < z ∨
        ¬ ([(a, (k₀ • q, true))].map Prod.fst).Pairwise (· ≤ ·)) := by
      rintro (h | h | h | h)
      · exact h (by simp [hex00])
      · exact h (by simp)
      · exact hz0 (by simpa using h)
      · exact h (by simp)
    have hpow : (([(a, (k₀ • q, true))].map Prod.fst : List I) : Multiset I).toFinsupp =
        Finsupp.single a 1 := by simp
    have hv1 : v 0 false = 1 := by
      have := hv0 0
      rwa [zero_smul, ite_eq_left rfl] at this
    rw [ite_eq_right hG, hchar, hpow, hv1, Polynomial.coeff_one_zero, hr1,
      Finsupp.single_eq_same]
    rcases (by omega : z = 0 ∨ z = -1) with rfl | rfl
    · rw [ite_eq_right (by omega), show (((0 : ℕ) : ℤ) - 0).toNat = 0 by simp, hM0,
        ite_eq_right (by simp), smul_zero]
    · rw [ite_eq_left rfl, show (((0 : ℕ) : ℤ) - -1).toNat = 1 by simp, hM1, ite_eq_left rfl]
      simp
  have hsub : Function.support W ⊆
      ((Finset.univ.image e₁ ∪ Finset.univ.image e₂ : Finset _) : Set _) := by
    intro s hs
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hshape s hs with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, Finset.mem_univ _, ha⟩
    · exact Or.inr ⟨a, Finset.mem_univ _, ha⟩
  have hdisj : Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂) := by
    rw [Finset.disjoint_left]
    intro s h h'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp h'
    have := congrArg (fun s => s.2.2.2.1.2) hc
    simp [e₁, e₂] at this
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_union hdisj,
    Finset.sum_image fun _ _ _ _ h => hinj₁ h, Finset.sum_image fun _ _ _ _ h => hinj₂ h,
    Finset.sum_congr rfl fun a _ => hval₁ a, Finset.sum_congr rfl fun a _ => hval₂ a]
  refine congrArg₂ (· + ·) ?_ ?_
  · split_ifs
    · exact b.sum_repr _
    · exact Finset.sum_const_zero
  · split_ifs
    · exact b.sum_repr _
    · exact Finset.sum_const_zero

end HodgeAtoms
