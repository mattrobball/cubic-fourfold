module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

public section

open scoped Classical

namespace HodgeAtoms

/-- Finiteness of lists of a fixed length of elements of `A` summing to a given index,
from finiteness of lists of nonzero elements. -/
theorem bulkAList_finite {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (n : ℕ) (s : L × (J →₀ ℕ)) :
    {l : List (L × (J →₀ ℕ)) | l.length = n ∧ (∀ y ∈ l, y ∈ A) ∧ l.sum = s}.Finite := by
  have hsum_mem : ∀ l : List (L × (J →₀ ℕ)), (∀ y ∈ l, y ∈ A) → l.sum ∈ A := by
    intro l
    induction l with
    | nil =>
      intro _
      exact A.zero_mem
    | cons x xs ih =>
      intro hl
      rw [List.sum_cons]
      exact A.add_mem (hl x (by simp)) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))
  have hfilter_sum : ∀ l : List (L × (J →₀ ℕ)),
      (l.filter fun y => decide (y ≠ 0)).sum = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      by_cases hx : x = 0
      · subst hx
        rw [List.filter_cons_of_neg (by simp), List.sum_cons, ih]
        simp
      · rw [List.filter_cons_of_pos (by simp [hx]), List.sum_cons, List.sum_cons, ih]
  have hlength_finite : ∀ (t : Finset (L × (J →₀ ℕ))) (k : ℕ),
      {l : List (L × (J →₀ ℕ)) | l.length = k ∧ ∀ y ∈ l, y ∈ t}.Finite := by
    intro t k
    induction k with
    | zero =>
      refine Set.Finite.subset (Set.finite_singleton ([] : List (L × (J →₀ ℕ)))) ?_
      intro l hl
      cases l with
      | nil => rfl
      | cons x xs => simp at hl
    | succ k ih =>
      refine Set.Finite.subset ((t.finite_toSet).biUnion fun x _ => ih.image (x :: ·)) ?_
      intro l hl
      cases l with
      | nil => simp at hl
      | cons x xs =>
        have hlen : xs.length = k := by
          have h1 := hl.1
          simp only [List.length_cons] at h1
          omega
        exact Set.mem_biUnion (Finset.mem_coe.mpr (hl.2 x (by simp)))
          ⟨xs, ⟨hlen, fun y hy => hl.2 y (List.mem_cons_of_mem x hy)⟩, rfl⟩
  by_cases hs : s ∈ A
  · have hfiber : ∀ l0 ∈ {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = s},
        {l : List (L × (J →₀ ℕ)) | l.length = n ∧ (∀ y ∈ l, y ∈ A) ∧
          l.filter (fun y => decide (y ≠ 0)) = l0}.Finite := by
      intro l0 _
      refine Set.Finite.subset (hlength_finite (insert 0 l0.toFinset) n) ?_
      rintro l ⟨hlen, _, hfilter⟩
      refine ⟨hlen, fun y hy => ?_⟩
      by_cases hy0 : y = 0
      · subst hy0
        simp
      · have hymem : y ∈ l.filter (fun y => decide (y ≠ 0)) :=
          List.mem_filter.mpr ⟨hy, by simp [hy0]⟩
        rw [hfilter] at hymem
        exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hymem)
    refine Set.Finite.subset ((hAfinite s hs).biUnion hfiber) ?_
    intro l hl
    refine Set.mem_biUnion ⟨?_, ?_⟩ ⟨hl.1, hl.2.1, rfl⟩
    · intro y hy
      have hy2 := List.mem_filter.mp hy
      exact ⟨hl.2.1 y hy2.1, of_decide_eq_true hy2.2⟩
    · rw [hfilter_sum]
      exact hl.2.2
  · refine Set.Finite.subset Set.finite_empty ?_
    intro l hl
    exact absurd (hl.2.2 ▸ hsum_mem l hl.2.1) hs

/-- If a zipWith product of family values is nonzero, every block lies in the
support submonoid `A` of the families. -/
theorem bulkZipProd_mem_of_ne_zero {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (A : AddSubmonoid (L × (J →₀ ℕ))) (Fs' : List ((L × (J →₀ ℕ)) → ℂ))
    (xs : List (L × (J →₀ ℕ)))
    (hsupp : ∀ G ∈ Fs', ∀ x, x ∉ A → G x = 0) (hlen : xs.length ≤ Fs'.length)
    (hprod : (Fs'.zipWith (fun G x => G x) xs).prod ≠ 0) : ∀ y ∈ xs, y ∈ A := by
    intro y hy
    by_contra hyA
    obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hy
    have hi' : i < Fs'.length := lt_of_lt_of_le hi hlen
    have hzi : (Fs'.zipWith (fun G x => G x) xs)[i]'(by
        rw [List.length_zipWith]
        omega) ≠ 0 := by
      intro hz0
      exact hprod (List.prod_eq_zero (hz0 ▸ List.getElem_mem _))
    rw [List.getElem_zipWith] at hzi
    exact hzi (hsupp _ (List.getElem_mem _) _ (hiy.symm ▸ hyA))

/-- Expansion of an iterated signed convolution product as a sum over block lists:
the coefficient at `s` is the sum over lists of blocks of the same length as the family
list, summing to `s`, of the Koszul sign of the concatenated sorted block words times
the product of the family values. -/
theorem bulkFamilyProdList_expand {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (Fs : List ((L × (J →₀ ℕ)) → ℂ))
    (hFs : ∀ F ∈ Fs, ∀ x, x ∉ A → F x = 0) (s : L × (J →₀ ℕ)) :
    bulkFamilyProdList theta Fs s =
      ∑ᶠ blocks : List (L × (J →₀ ℕ)),
        if blocks.length = Fs.length ∧ blocks.sum = s then
          ((bulkKoszulSign theta ((blocks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            (Fs.zipWith (fun F x => F x) blocks).prod
        else 0 := by
  have hsum_mem : ∀ l : List (L × (J →₀ ℕ)), (∀ y ∈ l, y ∈ A) → l.sum ∈ A := by
    intro l
    induction l with
    | nil =>
      intro _
      exact A.zero_mem
    | cons x xs ih =>
      intro hl
      rw [List.sum_cons]
      exact A.add_mem (hl x (by simp)) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))
  have hmem_of_prod : ∀ (Fs' : List ((L × (J →₀ ℕ)) → ℂ)) (xs : List (L × (J →₀ ℕ))),
      (∀ G ∈ Fs', ∀ x, x ∉ A → G x = 0) → xs.length ≤ Fs'.length →
      (Fs'.zipWith (fun G x => G x) xs).prod ≠ 0 → ∀ y ∈ xs, y ∈ A :=
    bulkZipProd_mem_of_ne_zero A
  have hsum_snd : ∀ l : List (L × (J →₀ ℕ)), (l.map Prod.snd).sum = l.sum.2 := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      show x.2 + (xs.map Prod.snd).sum = (x + xs.sum).2
      rw [ih]
      rfl
  induction Fs generalizing s with
  | nil =>
    by_cases hs : s = 0
    · subst hs
      simp only [bulkFamilyProdList_nil, if_true]
      rw [finsum_eq_single _ [] (fun blocks hblocks => ?_)]
      · simp [bulkKoszulSign_empty]
      · by_cases hlen : blocks.length = 0
        · exact absurd (List.length_eq_zero_iff.mp hlen) hblocks
        · rw [if_neg (fun h => hlen h.1)]
    · simp only [bulkFamilyProdList_nil]
      rw [if_neg hs]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun blocks => ?_
      by_cases hblocks : blocks = []
      · subst hblocks
        rw [if_neg (fun h => hs h.2.symm)]
      · have hlen : blocks.length ≠ 0 := by
          intro hl
          exact hblocks (List.length_eq_zero_iff.mp hl)
        rw [if_neg (fun h => hlen h.1)]
  | cons F Fs ih =>
    have hF : ∀ x, x ∉ A → F x = 0 := hFs F (by simp)
    have hFs' : ∀ G ∈ Fs, ∀ x, x ∉ A → G x = 0 :=
      fun G hG => hFs G (List.mem_cons_of_mem F hG)
    have hsuppFs : ∀ x, x ∉ A → bulkFamilyProdList theta Fs x = 0 :=
      bulkFamilyProdList_support theta A Fs hFs'
    have hstepA : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
            (bulkFamilyProdList theta Fs p.2) else 0) =
          ∑ᶠ xs : List (L × (J →₀ ℕ)),
            if p.1 + p.2 = s ∧ xs.length = Fs.length ∧ xs.sum = p.2 then
              (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
                (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  (Fs.zipWith (fun G x => G x) xs).prod)
            else 0 := by
      intro p
      by_cases hsum : p.1 + p.2 = s
      · rw [if_pos hsum, ih hFs' p.2, mul_finsum]
        refine finsum_congr fun xs => ?_
        by_cases hlen : xs.length = Fs.length <;> by_cases hxsum : xs.sum = p.2 <;>
          simp [hsum, hlen, hxsum] <;> ring
      · rw [if_neg hsum]
        symm
        refine finsum_eq_zero_of_forall_eq_zero fun xs => ?_
        rw [if_neg (fun h => hsum h.1)]
    set pairFinset : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
      (bulkPairFinite A hAfinite s).toFinset with hpairFinset
    set listFinset : (L × (J →₀ ℕ)) → Finset (List (L × (J →₀ ℕ))) :=
      fun y => (bulkAList_finite A hAfinite Fs.length y).toFinset with hlistFinset
    set sigmaFinset : Finset (((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) × List (L × (J →₀ ℕ))) :=
      (pairFinset ×ˢ ((pairFinset.image Prod.snd).biUnion listFinset)).filter
        (fun t => t.2 ∈ listFinset t.1.2) with hsigmaFinset
    have hsigma_mem : ∀ t : ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) × List (L × (J →₀ ℕ)),
        t ∈ sigmaFinset ↔ t.1 ∈ pairFinset ∧ t.2 ∈ listFinset t.1.2 := by
      intro t
      constructor
      · intro ht
        exact ⟨(Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
      · rintro ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, ?_⟩, h2⟩
        exact Finset.mem_biUnion.mpr ⟨t.1.2, Finset.mem_image.mpr ⟨t.1, h1, rfl⟩, h2⟩
    have hpair_mem : ∀ p, p ∈ pairFinset ↔ p.1 + p.2 = s ∧ p.1 ∈ A ∧ p.2 ∈ A := by
      intro p
      show p ∈ (bulkPairFinite A hAfinite s).toFinset ↔ _
      exact (bulkPairFinite A hAfinite s).mem_toFinset
    have hlist_mem : ∀ (y : L × (J →₀ ℕ)) (xs : List (L × (J →₀ ℕ))),
        xs ∈ listFinset y ↔ xs.length = Fs.length ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y := by
      intro y xs
      show xs ∈ (bulkAList_finite A hAfinite Fs.length y).toFinset ↔ _
      exact (bulkAList_finite A hAfinite Fs.length y).mem_toFinset
    have hGzero : ∀ (p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) (xs : List (L × (J →₀ ℕ))),
        xs ∉ listFinset p.2 →
        (if p.1 + p.2 = s ∧ xs.length = Fs.length ∧ xs.sum = p.2 then
          (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
            (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
              (Fs.zipWith (fun G x => G x) xs).prod)
        else 0) = 0 := by
      intro p xs hxs
      by_cases hcond : p.1 + p.2 = s ∧ xs.length = Fs.length ∧ xs.sum = p.2
      · rw [if_pos hcond]
        have hnotmem : ¬ ∀ y ∈ xs, y ∈ A :=
          fun hm => hxs ((hlist_mem p.2 xs).mpr ⟨hcond.2.1, hm, hcond.2.2⟩)
        have hprod0 : (Fs.zipWith (fun G x => G x) xs).prod = 0 := by
          by_contra hne
          exact hnotmem (hmem_of_prod Fs xs hFs' (le_of_eq hcond.2.1) hne)
        simp [hprod0]
      · rw [if_neg hcond]
    have hH' : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (∑ᶠ xs ∈ listFinset p.2,
          if p.1 + p.2 = s ∧ xs.length = Fs.length ∧ xs.sum = p.2 then
            (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
              (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                (Fs.zipWith (fun G x => G x) xs).prod)
          else 0) =
        (if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
            (bulkFamilyProdList theta Fs p.2) else 0) := by
      intro p
      rw [hstepA p, finsum_mem_finset_eq_sum]
      refine (finsum_eq_sum_of_support_subset _ ?_).symm
      intro xs hxs
      by_contra hnot
      exact (Function.mem_support.mp hxs)
        (hGzero p xs (fun h => hnot (Finset.mem_coe.mpr h)))
    have houter0 : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), p ∉ pairFinset →
        (∑ᶠ xs ∈ listFinset p.2,
          if p.1 + p.2 = s ∧ xs.length = Fs.length ∧ xs.sum = p.2 then
            (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
              (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                (Fs.zipWith (fun G x => G x) xs).prod)
          else 0) = 0 := by
      intro p hp
      rw [hH' p]
      have hp' : ¬ (p.1 + p.2 = s ∧ p.1 ∈ A ∧ p.2 ∈ A) := by
        intro hc
        exact hp ((hpair_mem p).mpr hc)
      by_cases hsum : p.1 + p.2 = s
      · rw [if_pos hsum]
        push_neg at hp'
        by_cases hp1 : p.1 ∈ A
        · have hp2 : p.2 ∉ A := hp' hsum hp1
          rw [hsuppFs p.2 hp2]
          simp
        · rw [hF p.1 hp1]
          simp
      · rw [if_neg hsum]
    have hsign : ∀ (x : L × (J →₀ ℕ)) (xs : List (L × (J →₀ ℕ))),
        ((bulkKoszulSign theta (((x :: xs).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) =
          (bulkProdSign theta x xs.sum : ℂ) *
            ((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) := by
      intro x xs
      have hconcat : ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) : Multiset J) =
          (xs.sum.2).toMultiset := by
        have h1 : (xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) =
            ((xs.map Prod.snd).flatMap fun m => m.toMultiset.sort (· ≤ ·)) := by
          rw [List.flatMap_map]
        rw [h1, bulkConcatSort_multiset, hsum_snd]
      have h1 : bulkKoszulSign theta
            (((x :: xs).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) =
          bulkKoszulSign theta (x.2.toMultiset.sort (· ≤ ·) ++
            xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get := by
        rw [List.flatMap_cons]
      have h2 : bulkKoszulSign theta (x.2.toMultiset.sort (· ≤ ·) ++
            xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get =
          (-1) ^ bulkCrossExp theta x.2 xs.sum.2 *
            bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) := by
        rw [bulkKoszulSign_append_get, bulkKoszulSign_sort_get,
          bulkCrossList_sort_of_multiset theta x.2 xs.sum.2 _ hconcat]
        ring
      have h3 : bulkProdSign theta x xs.sum =
          (-1) ^ bulkCrossExp theta x.2 xs.sum.2 := bulkProdSign_eq theta x xs.sum
      rw [h1, h2, ← h3]
      push_cast
      ring
    have hsuppOuter : Function.support (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        ∑ᶠ xs ∈ listFinset p.2,
          if p.1 + p.2 = s ∧ xs.length = Fs.length ∧ xs.sum = p.2 then
            (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
              (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                (Fs.zipWith (fun G x => G x) xs).prod)
          else 0) ⊆ ↑pairFinset := by
      intro p hp
      by_contra hnot
      exact (Function.mem_support.mp hp)
        (houter0 p (fun h => hnot (Finset.mem_coe.mpr h)))
    calc bulkFamilyProdList theta (F :: Fs) s
        = ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
            (if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
              (bulkFamilyProdList theta Fs p.2) else 0) := by
          rw [bulkFamilyProdList_cons, bulkFamilyProd_def]
      _ = ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
            ∑ᶠ xs ∈ listFinset p.2,
              (if p.1 + p.2 = s ∧ xs.length = Fs.length ∧ xs.sum = p.2 then
                (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
                  (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                    (Fs.zipWith (fun G x => G x) xs).prod)
              else 0) := by
          exact finsum_congr fun p => (hH' p).symm
      _ = ∑ᶠ p ∈ pairFinset,
            ∑ᶠ xs ∈ listFinset p.2,
              (if p.1 + p.2 = s ∧ xs.length = Fs.length ∧ xs.sum = p.2 then
                (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
                  (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                    (Fs.zipWith (fun G x => G x) xs).prod)
              else 0) := by
          conv_rhs => rw [finsum_mem_finset_eq_sum]
          exact finsum_eq_sum_of_support_subset _ hsuppOuter
      _ = ∑ᶠ t ∈ sigmaFinset,
            (if t.1.1 + t.1.2 = s ∧ t.2.length = Fs.length ∧ t.2.sum = t.1.2 then
              (bulkProdSign theta t.1.1 t.1.2 : ℂ) * F t.1.1 *
                (((bulkKoszulSign theta ((t.2.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  (Fs.zipWith (fun G x => G x) t.2).prod)
            else 0) := by
          simp only [finsum_mem_finset_eq_sum]
          rw [hsigmaFinset, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun p hp => ?_
          refine (Finset.sum_congr rfl fun xs hxs => (if_pos hxs).symm).trans
            (Finset.sum_subset ?_ ?_)
          · intro xs hxs
            exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hxs⟩
          · intro xs _ hxsnot
            rw [if_neg hxsnot]
      _ = ∑ᶠ t ∈ sigmaFinset,
            (if (t.1.1 :: t.2).length = (F :: Fs).length ∧ (t.1.1 :: t.2).sum = s then
              ((bulkKoszulSign theta (((t.1.1 :: t.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((F :: Fs).zipWith (fun G x => G x) (t.1.1 :: t.2)).prod
            else 0) := by
          refine finsum_mem_congr rfl fun t ht => ?_
          have ht1 : t.1 ∈ pairFinset := ((hsigma_mem t).mp ht).1
          have ht2 : t.2 ∈ listFinset t.1.2 := ((hsigma_mem t).mp ht).2
          obtain ⟨hsum, -, -⟩ := (hpair_mem t.1).mp ht1
          obtain ⟨hlen, -, hxsum⟩ := (hlist_mem t.1.2 t.2).mp ht2
          have hcond1 : t.1.1 + t.1.2 = s ∧ t.2.length = Fs.length ∧ t.2.sum = t.1.2 :=
            ⟨hsum, hlen, hxsum⟩
          have hcond2 : (t.1.1 :: t.2).length = (F :: Fs).length ∧ (t.1.1 :: t.2).sum = s := by
            constructor
            · simp [hlen]
            · show t.1.1 + t.2.sum = s
              rw [hxsum]
              exact hsum
          rw [if_pos hcond1, if_pos hcond2, hsign t.1.1 t.2, hxsum]
          simp only [List.zipWith_cons_cons, List.prod_cons]
          ring
      _ = ∑ᶠ l ∈ sigmaFinset.image (fun t => t.1.1 :: t.2),
            (if l.length = (F :: Fs).length ∧ l.sum = s then
              ((bulkKoszulSign theta ((l.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((F :: Fs).zipWith (fun G x => G x) l).prod
            else 0) := by
          rw [finsum_mem_finset_eq_sum, finsum_mem_finset_eq_sum, Finset.sum_image]
          intro t ht t' ht' hteq
          obtain ⟨⟨x, y⟩, xs⟩ := t
          obtain ⟨⟨x', y'⟩, xs'⟩ := t'
          simp only [List.cons.injEq] at hteq
          obtain ⟨rfl, rfl⟩ := hteq
          have hy : y = xs.sum := ((hlist_mem y xs).mp (((hsigma_mem _).mp ht).2)).2.2.symm
          have hy' : y' = xs.sum := ((hlist_mem y' xs).mp (((hsigma_mem _).mp ht').2)).2.2.symm
          rw [hy, hy']
      _ = ∑ᶠ l : List (L × (J →₀ ℕ)),
            (if l.length = (F :: Fs).length ∧ l.sum = s then
              ((bulkKoszulSign theta ((l.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((F :: Fs).zipWith (fun G x => G x) l).prod
            else 0) := by
          symm
          rw [finsum_mem_finset_eq_sum]
          refine finsum_eq_sum_of_support_subset _ ?_
          intro l hl
          rw [Function.mem_support] at hl
          by_cases hcond : l.length = (F :: Fs).length ∧ l.sum = s
          · rw [if_pos hcond] at hl
            have hprod0 : ((F :: Fs).zipWith (fun G x => G x) l).prod ≠ 0 :=
              fun h0 => hl (by simp [h0])
            have hmemA : ∀ y ∈ l, y ∈ A :=
              hmem_of_prod (F :: Fs) l hFs (le_of_eq hcond.1) hprod0
            cases l with
            | nil =>
              simp at hcond
            | cons x xs =>
              refine Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨((x, xs.sum), xs), ?_, rfl⟩)
              apply (hsigma_mem _).mpr
              constructor
              · apply (hpair_mem _).mpr
                refine ⟨?_, hmemA x (by simp), hsum_mem xs (fun y hy => hmemA y (List.mem_cons_of_mem x hy))⟩
                show x + xs.sum = s
                exact hcond.2
              · apply (hlist_mem xs.sum xs).mpr
                refine ⟨?_, fun y hy => hmemA y (List.mem_cons_of_mem x hy), rfl⟩
                have h1 := hcond.1
                simp only [List.length_cons] at h1
                omega
          · rw [if_neg hcond] at hl
            exact absurd rfl hl

end HodgeAtoms
