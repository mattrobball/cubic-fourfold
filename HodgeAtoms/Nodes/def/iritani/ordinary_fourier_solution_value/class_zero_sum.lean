module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.marked_value

public section

open scoped Classical

namespace HodgeAtoms

/-- The sum of the terms of a solution value `M(τ)v` at the trivial exponent and at a bulk monomial
`m`, when `v` is the unit at all smaller monomials: only the term of `v` and, at inverse loop power
one, the term of `τ` remain. The solution `M` enters through its values at the trivial curve class.
-/
@[blueprint "ordinary_fourier_solution_class_zero_sum"]
theorem finsum_class_zero_unit {A H D I J L : Type*} [CommRing A] [Ring H] [Module A H] [Zero D]
    [LinearOrder I] [Fintype I] [AddCommMonoid L]
    (exponent : D → L) (character : D → A) (b : Module.Basis I A H) (u : I) (hu : b u = 1)
    (M : I → D → (I →₀ ℕ) → ℕ → H)
    (hM0 : ∀ a d m, M a d m 0 = if d = 0 ∧ m = 0 then b a else 0)
    (hM00 : ∀ a j, M a 0 0 (j + 1) = 0)
    (hM1 : ∀ i, M u 0 (Finsupp.single i 1) 1 = b i)
    (hM2 : ∀ P : I →₀ ℕ, P ≠ 0 → (∀ i, P ≠ Finsupp.single i 1) → M u 0 P 1 = 0)
    (C : AddSubmonoid L) (hC : ∀ a ∈ C, ∀ c ∈ C, a + c = 0 → a = 0 ∧ c = 0)
    (hexC : ∀ d, exponent d ∈ C) (hex0 : ∀ d, exponent d = 0 → d = 0)
    (hex00 : exponent 0 = 0) (hchar : character 0 = 1)
    (t : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (hsupp : ∀ l m, l ∉ C → t l m = 0 ∧ v l m = 0) (ht0 : t 0 0 = 0)
    (m : J →₀ ℕ) (hlt : ∀ m' < m, v 0 m' = if m' = 0 then 1 else 0)
    (σ : L × (J →₀ ℕ) → List (L × (J →₀ ℕ)) → A)
    (hσ₁ : σ (0, m) [] = 1) (hσ₂ : σ (0, 0) [(0, m)] = 1)
    (z : ℤ) (hz : -1 ≤ z)
    (W : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))) → H)
    (hW : ∀ d k a w F, W (d, k, a, w, F) =
      if exponent d + (w.1 + (F.map fun y : I × (L × (J →₀ ℕ)) => y.2.1).sum) ≠ 0 ∨
          w.2 + (F.map fun y => y.2.2).sum ≠ m ∨ (k : ℤ) < z ∨
          ¬ (F.map Prod.fst).Pairwise (· ≤ ·) then 0
      else (σ w (F.map Prod.snd) * character d * (b.repr ((v w.1 w.2).coeff k) a *
          (F.map fun y => b.repr (t y.2.1 y.2.2) y.1).prod)) •
        M a d ((F.map Prod.fst : List I) : Multiset I).toFinsupp ((k : ℤ) - z).toNat) :
    ∑ᶠ s, W s = if 0 ≤ z then (v 0 m).coeff z.toNat else t 0 m := by
  have hr1 : b.repr 1 = Finsupp.single u 1 := by rw [← hu, b.repr_self]
  let e₁ : I → D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))) := fun a =>
    (0, z.toNat, a, (0, m), [])
  let e₂ : I → D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ))) := fun a =>
    (0, 0, u, (0, 0), [(a, (0, m))])
  have hinj₁ : Function.Injective e₁ := fun _ _ h => congrArg (fun s => s.2.2.1) h
  have hinj₂ : Function.Injective e₂ := by
    intro a c h
    simp only [e₂, Prod.mk.injEq, List.cons.injEq, true_and, and_true] at h
    exact h
  have hshape : ∀ s, W s ≠ 0 → (∃ a, e₁ a = s) ∨ ∃ a, e₂ a = s := by
    rintro ⟨d, k, a, ⟨w, n⟩, F⟩ hs
    rw [hW] at hs
    have hG : ¬ _ := fun h => hs (ite_eq_left h)
    rw [ite_eq_right hG] at hs
    push Not at hG
    obtain ⟨hl, hm, hkz, -⟩ := hG
    dsimp only at hl hm hs
    have hrne : b.repr ((v w n).coeff k) a ≠ 0 := fun h => hs (by simp [h])
    have hvne : v w n ≠ 0 := fun h => hrne (by rw [h, Polynomial.coeff_zero]; simp)
    have hfac : ∀ y ∈ F, t y.2.1 y.2.2 ≠ 0 := fun y hy h => hs (by
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, by rw [h, map_zero, Finsupp.zero_apply]⟩),
        mul_zero, mul_zero, zero_smul])
    have hMne : M a d ((F.map Prod.fst : List I) : Multiset I).toFinsupp
        ((k : ℤ) - z).toNat ≠ 0 := fun h => hs (by rw [h, smul_zero])
    have hwC : w ∈ C := by
      by_contra h
      exact hvne (hsupp _ _ h).2
    have hFC : ∀ y ∈ F.map (fun y : I × (L × (J →₀ ℕ)) => y.2.1), y ∈ C := by
      intro y hy
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
      by_contra h
      exact hfac y' hy' (hsupp _ _ h).1
    obtain ⟨hd0, hr⟩ := hC _ (hexC d) _ (C.add_mem hwC (C.list_sum_mem hFC)) hl
    obtain ⟨hw0, hFs⟩ := hC _ hwC _ (C.list_sum_mem hFC) hr
    have hFz : ∀ y ∈ F.map fun y : I × (L × (J →₀ ℕ)) => y.2.1, y = 0 := fun y hy =>
      (exists_nsmul_of_list_sum_eq_nsmul C 0
        (fun a ha c hc k h => ⟨k, 0, by
          obtain ⟨h1, h2⟩ := hC a ha c hc (h.trans (smul_zero k))
          exact ⟨h1.trans (smul_zero k).symm, h2.trans (smul_zero 0).symm, add_zero k⟩⟩)
        _ hFC 0 (hFs.trans (smul_zero 0).symm) y hy).elim fun i hi => hi.trans (smul_zero i)
    have hd : d = 0 := hex0 d hd0
    subst hd hw0
    by_cases hF : F = []
    · left
      subst hF
      have hn : n = m := by simpa using hm
      subst hn
      have hk : ((k : ℤ) - z).toNat = 0 := by
        by_contra hne
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hne
        apply hMne
        rw [hn']
        exact (congrArg (fun p => M a 0 p (n' + 1)) (by simp)).trans (hM00 a n')
      have hk' : k = z.toNat := by omega
      exact ⟨a, by rw [hk']⟩
    · right
      obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil F hF
      have hne0 : y₀.2.2 ≠ 0 := by
        intro h
        apply hfac y₀ hy₀
        rw [h, hFz _ (List.mem_map.mpr ⟨y₀, hy₀, rfl⟩), ht0]
      have hle : y₀.2.2 ≤ (F.map fun y => y.2.2).sum :=
        List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.mpr ⟨y₀, hy₀, rfl⟩)
      have hnlt : n < m := by
        refine lt_of_le_of_ne (hm ▸ le_self_add) fun h => hne0 ?_
        have h2 : (F.map fun y => y.2.2).sum = 0 := by
          have h3 : n + (F.map fun y => y.2.2).sum = n + 0 := by rw [hm, add_zero, h]
          exact add_left_cancel h3
        exact le_antisymm (h2 ▸ hle) zero_le
      have hv := hlt n hnlt
      have hn0 : n = 0 := by
        by_contra h
        exact hvne (by rw [hv, ite_eq_right h])
      subst hn0
      rw [ite_eq_left rfl] at hv
      have hk : k = 0 := by
        by_contra h
        apply hrne
        rw [hv, Polynomial.coeff_one, ite_eq_right h, map_zero, Finsupp.zero_apply]
      subst hk
      have ha : a = u := by
        by_contra h
        apply hrne
        rw [hv, Polynomial.coeff_one, ite_eq_left rfl, hr1, Finsupp.single_eq_of_ne h]
      subst ha
      have hP0 : ((F.map Prod.fst : List I) : Multiset I).toFinsupp ≠ 0 := by
        intro h
        apply hF
        have h1 : ((F.map Prod.fst : List I) : Multiset I) = 0 :=
          Multiset.toFinsupp.injective (h.trans (map_zero _).symm)
        simpa using h1
      have hz1 : z = -1 := by
        by_contra hz1
        have hz0 : z = 0 := by push_cast at hkz; omega
        subst hz0
        apply hMne
        rw [show (((0 : ℕ) : ℤ) - 0).toNat = 0 by simp, hM0, ite_eq_right fun h => hP0 h.2]
      subst hz1
      rw [show (((0 : ℕ) : ℤ) - -1).toNat = 1 by simp] at hMne
      obtain ⟨i, hi⟩ : ∃ i, ((F.map Prod.fst : List I) : Multiset I).toFinsupp =
          Finsupp.single i 1 := by
        by_contra h
        push Not at h
        exact hMne (hM2 _ hP0 h)
      have hlen : F.length = 1 := by
        have h1 := congrArg Multiset.card (congrArg Finsupp.toMultiset hi)
        simpa using h1
      obtain ⟨⟨y1, y2, y3⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hy2 : y2 = 0 := hFz _ (List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩)
      have hy3 : y3 = m := by simpa using hm
      subst hy2 hy3
      exact ⟨y1, rfl⟩
  have hval₁ : ∀ a, W (e₁ a) =
      if 0 ≤ z then b.repr ((v 0 m).coeff z.toNat) a • b a else 0 := by
    intro a
    simp only [e₁]
    rw [hW]
    have hG : ¬ (exponent 0 + ((0 : L) +
        (([] : List (I × (L × (J →₀ ℕ)))).map fun y => y.2.1).sum) ≠ 0 ∨
        m + (([] : List (I × (L × (J →₀ ℕ)))).map fun y => y.2.2).sum ≠ m ∨
        ((z.toNat : ℕ) : ℤ) < z ∨
        ¬ (([] : List (I × (L × (J →₀ ℕ)))).map Prod.fst).Pairwise (· ≤ ·)) := by
      rintro (h | h | h | h)
      · exact h (by simp [hex00])
      · exact h (by simp)
      · omega
      · exact h (by simp)
    have hm : ((([] : List (I × (L × (J →₀ ℕ)))).map Prod.fst : List I) :
        Multiset I).toFinsupp = 0 := by simp
    rw [ite_eq_right hG, hchar, hm, List.map_nil, hσ₁]
    by_cases h : 0 ≤ z
    · rw [ite_eq_left h, show ((z.toNat : ℤ) - z).toNat = 0 by omega, hM0,
        ite_eq_left ⟨rfl, rfl⟩]
      simp
    · rw [ite_eq_right h, show ((z.toNat : ℤ) - z).toNat = 0 + 1 by omega, hM00, smul_zero]
  have hval₂ : ∀ a : I, W (e₂ a) = if 0 ≤ z then 0 else b.repr (t 0 m) a • b a := by
    intro a
    simp only [e₂]
    rw [hW]
    by_cases hz0 : 0 < z
    · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (by simpa using hz0)))), ite_eq_left hz0.le]
    have hG : ¬ (exponent 0 + ((0 : L) +
        ([(a, ((0 : L), m))].map fun y => y.2.1).sum) ≠ 0 ∨
        (0 : J →₀ ℕ) + ([(a, ((0 : L), m))].map fun y => y.2.2).sum ≠ m ∨
        ((0 : ℕ) : ℤ) < z ∨
        ¬ ([(a, ((0 : L), m))].map Prod.fst).Pairwise (· ≤ ·)) := by
      rintro (h | h | h | h)
      · exact h (by simp [hex00])
      · exact h (by simp)
      · exact hz0 (by simpa using h)
      · exact h (by simp)
    have hpow : (([(a, ((0 : L), m))].map Prod.fst : List I) : Multiset I).toFinsupp =
        Finsupp.single a 1 := by simp
    rw [ite_eq_right hG, hchar, hpow]
    by_cases hm : m = 0
    · subst hm
      simp [ht0]
    have hv1 : v 0 0 = 1 := by
      rw [hlt 0 (pos_iff_ne_zero.mpr hm), ite_eq_left rfl]
    rw [hv1, Polynomial.coeff_one, ite_eq_left rfl, hr1, Finsupp.single_eq_same]
    rcases (by omega : z = 0 ∨ z = -1) with rfl | rfl
    · rw [ite_eq_left le_rfl, show (((0 : ℕ) : ℤ) - 0).toNat = 0 by simp, hM0,
        ite_eq_right (by simp), smul_zero]
    · rw [ite_eq_right (by omega), show (((0 : ℕ) : ℤ) - -1).toNat = 1 by simp, hM1]
      simp [hσ₂]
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
    have := congrArg (fun s => s.2.2.2.2.length) hc
    simp [e₁, e₂] at this
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_union hdisj,
    Finset.sum_image fun _ _ _ _ h => hinj₁ h, Finset.sum_image fun _ _ _ _ h => hinj₂ h,
    Finset.sum_congr rfl fun a _ => hval₁ a, Finset.sum_congr rfl fun a _ => hval₂ a]
  by_cases h : 0 ≤ z
  · simp only [ite_eq_left h, Finset.sum_const_zero, add_zero]
    exact b.sum_repr _
  · simp only [ite_eq_right h, Finset.sum_const_zero, zero_add]
    exact b.sum_repr _

end HodgeAtoms
