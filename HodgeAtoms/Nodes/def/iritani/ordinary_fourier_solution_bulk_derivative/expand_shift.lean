module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.prodlist_expand
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Algebra.BigOperators.Finprod

public section

open scoped Classical

namespace HodgeAtoms

/-- Expansion of an iterated signed convolution product whose head family is
supported on `A` after shifting the monomial by a fixed monomial `c`, the remaining families
being supported on `A`. -/
theorem bulkFamilyProdList_expand_head_shifted {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (c : J →₀ ℕ) (F : (L × (J →₀ ℕ)) → ℂ)
    (hF : ∀ x, (x.1, x.2 + c) ∉ A → F x = 0)
    (Fs : List ((L × (J →₀ ℕ)) → ℂ))
    (hFs : ∀ G ∈ Fs, ∀ x, x ∉ A → G x = 0) (s : L × (J →₀ ℕ)) :
    bulkFamilyProdList theta (F :: Fs) s =
      ∑ᶠ blocks : List (L × (J →₀ ℕ)),
        if blocks.length = (F :: Fs).length ∧ blocks.sum = s then
          ((bulkKoszulSign theta ((blocks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((F :: Fs).zipWith (fun G x => G x) blocks).prod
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
  have hsum_snd : ∀ l : List (L × (J →₀ ℕ)), (l.map Prod.snd).sum = l.sum.2 :=
    bulkListSum_snd
  induction Fs generalizing s with
  | nil =>
    have hprod0 : ∀ x : L × (J →₀ ℕ), bulkProdSign theta x 0 = 1 := by
      intro x
      rw [bulkProdSign_eq, bulkCrossExp_def]
      simp [Finsupp.sum]
    have hsingle : bulkFamilyProdList theta [F] s = F s := by
      rw [bulkFamilyProdList_cons, bulkFamilyProdList_nil, bulkFamilyProd_def]
      rw [finsum_eq_single _ (s, 0) (fun p hp => ?_)]
      · simp [hprod0]
      · by_cases hsum : p.1 + p.2 = s
        · rw [if_pos hsum]
          by_cases hp2 : p.2 = 0
          · exfalso
            apply hp
            have hp1 : p.1 = s := by
              have h := hsum
              rw [hp2, add_zero] at h
              exact h
            exact Prod.ext hp1 hp2
          · simp [hp2]
        · rw [if_neg hsum]
    rw [hsingle]
    symm
    rw [finsum_eq_single _ [s] (fun blocks hblocks => ?_)]
    · have hcond : ([s] : List (L × (J →₀ ℕ))).length = [F].length ∧
          ([s] : List (L × (J →₀ ℕ))).sum = s := by simp
      rw [if_pos hcond]
      have hsign : bulkKoszulSign theta
          (([s].flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) = 1 := by
        have hflat : ([s].flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) =
            s.2.toMultiset.sort (· ≤ ·) := by simp
        rw [hflat]
        exact bulkKoszulSign_sort_get theta s.2
      simp [hsign]
    · by_cases hcond : blocks.length = [F].length ∧ blocks.sum = s
      · rw [if_pos hcond]
        exfalso
        apply hblocks
        obtain ⟨x, hx⟩ : ∃ x, blocks = [x] := by
          have hlen : blocks.length = 1 := hcond.1
          exact List.length_eq_one_iff.mp hlen
        have hxs : x = s := by
          have h := hcond.2
          rw [hx] at h
          simpa using h
        rw [hx, hxs]
      · rw [if_neg hcond]
  | cons G Gs ih =>
    have hFs' : ∀ H ∈ (G :: Gs), ∀ x, x ∉ A → H x = 0 := hFs
    have hsuppTail : ∀ x, x ∉ A → bulkFamilyProdList theta (G :: Gs) x = 0 :=
      bulkFamilyProdList_support theta A (G :: Gs) hFs'
    have hstepA : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
            (bulkFamilyProdList theta (G :: Gs) p.2) else 0) =
          ∑ᶠ xs : List (L × (J →₀ ℕ)),
            if p.1 + p.2 = s ∧ xs.length = (G :: Gs).length ∧ xs.sum = p.2 then
              (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
                (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  ((G :: Gs).zipWith (fun H x => H x) xs).prod)
            else 0 := by
      intro p
      by_cases hsum : p.1 + p.2 = s
      · rw [if_pos hsum, bulkFamilyProdList_expand theta A hAfinite (G :: Gs) hFs' p.2, mul_finsum]
        refine finsum_congr fun xs => ?_
        by_cases hlen : xs.length = (G :: Gs).length <;> by_cases hxsum : xs.sum = p.2 <;>
          simp [hsum, hlen, hxsum] <;> ring
      · rw [if_neg hsum]
        symm
        refine finsum_eq_zero_of_forall_eq_zero fun xs => ?_
        rw [if_neg (fun h => hsum h.1)]
    have hpairFin' : {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
        (p.1.1, p.1.2 + c) ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = s}.Finite := by
      refine Set.Finite.subset ((bulkPairFinite A hAfinite (s.1, s.2 + c)).image
        (fun uv => ((uv.1.1, uv.1.2 - c), uv.2))) ?_
      rintro p ⟨hp1A, hp2A, hpsum⟩
      have hsub : (p.1.2 + c) - c = p.1.2 := add_tsub_cancel_right _ _
      refine ⟨(p.1 + (0, c), p.2), ⟨?_, ?_, hp2A⟩, ?_⟩
      · apply Prod.ext
        · show (p.1 + (0, c)).1 + p.2.1 = s.1
          have h1 := congrArg Prod.fst hpsum
          show p.1.1 + 0 + p.2.1 = s.1
          rw [add_zero]
          exact h1
        · show ((p.1 + (0, c)).2) + p.2.2 = s.2 + c
          have h2 := congrArg Prod.snd hpsum
          show (p.1.2 + c) + p.2.2 = s.2 + c
          rw [add_right_comm]
          exact congrArg (· + c) h2
      · show p.1 + (0, c) ∈ A
        have heq : p.1 + (0, c) = (p.1.1, p.1.2 + c) :=
          Prod.ext (add_zero _) rfl
        rw [heq]
        exact hp1A
      · refine Prod.ext ?_ rfl
        refine Prod.ext ?_ ?_
        · show p.1.1 + 0 = p.1.1
          exact add_zero _
        · show p.1.2 + c - c = p.1.2
          exact hsub
    set pairFinset : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
      hpairFin'.toFinset with hpairFinset
    set listFinset : (L × (J →₀ ℕ)) → Finset (List (L × (J →₀ ℕ))) :=
      fun y => (bulkAList_finite A hAfinite (G :: Gs).length y).toFinset with hlistFinset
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
    have hpair_mem : ∀ p, p ∈ pairFinset ↔
        (p.1.1, p.1.2 + c) ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = s := by
      intro p
      show p ∈ hpairFin'.toFinset ↔ _
      exact hpairFin'.mem_toFinset
    have hlist_mem : ∀ (y : L × (J →₀ ℕ)) (xs : List (L × (J →₀ ℕ))),
        xs ∈ listFinset y ↔ xs.length = (G :: Gs).length ∧ (∀ z ∈ xs, z ∈ A) ∧ xs.sum = y := by
      intro y xs
      show xs ∈ (bulkAList_finite A hAfinite (G :: Gs).length y).toFinset ↔ _
      exact (bulkAList_finite A hAfinite (G :: Gs).length y).mem_toFinset
    have hmem_of_prod : ∀ (Fs' : List ((L × (J →₀ ℕ)) → ℂ)) (xs : List (L × (J →₀ ℕ))),
        (∀ H ∈ Fs', ∀ x, x ∉ A → H x = 0) → xs.length ≤ Fs'.length →
        (Fs'.zipWith (fun H x => H x) xs).prod ≠ 0 → ∀ y ∈ xs, y ∈ A :=
      bulkZipProd_mem_of_ne_zero A
    have hGzero : ∀ (p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) (xs : List (L × (J →₀ ℕ))),
        xs ∉ listFinset p.2 →
        (if p.1 + p.2 = s ∧ xs.length = (G :: Gs).length ∧ xs.sum = p.2 then
          (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
            (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
              ((G :: Gs).zipWith (fun H x => H x) xs).prod)
        else 0) = 0 := by
      intro p xs hxs
      by_cases hcond : p.1 + p.2 = s ∧ xs.length = (G :: Gs).length ∧ xs.sum = p.2
      · rw [if_pos hcond]
        have hnotmem : ¬ ∀ y ∈ xs, y ∈ A :=
          fun hm => hxs ((hlist_mem p.2 xs).mpr ⟨hcond.2.1, hm, hcond.2.2⟩)
        have hprod0 : ((G :: Gs).zipWith (fun H x => H x) xs).prod = 0 := by
          by_contra hne
          exact hnotmem (hmem_of_prod (G :: Gs) xs hFs' (le_of_eq hcond.2.1) hne)
        simp [hprod0]
      · rw [if_neg hcond]
    have hH' : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (∑ᶠ xs ∈ listFinset p.2,
          if p.1 + p.2 = s ∧ xs.length = (G :: Gs).length ∧ xs.sum = p.2 then
            (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
              (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((G :: Gs).zipWith (fun H x => H x) xs).prod)
          else 0) =
        (if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
            (bulkFamilyProdList theta (G :: Gs) p.2) else 0) := by
      intro p
      rw [hstepA p, finsum_mem_finset_eq_sum]
      refine (finsum_eq_sum_of_support_subset _ ?_).symm
      intro xs hxs
      by_contra hnot
      exact (Function.mem_support.mp hxs)
        (hGzero p xs (fun h => hnot (Finset.mem_coe.mpr h)))
    have houter0 : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), p ∉ pairFinset →
        (∑ᶠ xs ∈ listFinset p.2,
          if p.1 + p.2 = s ∧ xs.length = (G :: Gs).length ∧ xs.sum = p.2 then
            (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
              (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((G :: Gs).zipWith (fun H x => H x) xs).prod)
          else 0) = 0 := by
      intro p hp
      rw [hH' p]
      have hp' : ¬ ((p.1.1, p.1.2 + c) ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = s) :=
        fun hc => hp ((hpair_mem p).mpr hc)
      by_cases hsum : p.1 + p.2 = s
      · rw [if_pos hsum]
        by_cases hp1 : (p.1.1, p.1.2 + c) ∈ A
        · have hp2 : p.2 ∉ A := fun h2 => hp' ⟨hp1, h2, hsum⟩
          rw [hsuppTail p.2 hp2]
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
          if p.1 + p.2 = s ∧ xs.length = (G :: Gs).length ∧ xs.sum = p.2 then
            (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
              (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((G :: Gs).zipWith (fun H x => H x) xs).prod)
          else 0) ⊆ ↑pairFinset := by
      intro p hp
      by_contra hnot
      exact (Function.mem_support.mp hp)
        (houter0 p (fun h => hnot (Finset.mem_coe.mpr h)))
    calc bulkFamilyProdList theta (F :: G :: Gs) s
        = ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
            (if p.1 + p.2 = s then (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
              (bulkFamilyProdList theta (G :: Gs) p.2) else 0) := by
          rw [bulkFamilyProdList_cons, bulkFamilyProd_def]
      _ = ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
            ∑ᶠ xs ∈ listFinset p.2,
              (if p.1 + p.2 = s ∧ xs.length = (G :: Gs).length ∧ xs.sum = p.2 then
                (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
                  (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                    ((G :: Gs).zipWith (fun H x => H x) xs).prod)
              else 0) := by
          exact finsum_congr fun p => (hH' p).symm
      _ = ∑ᶠ p ∈ pairFinset,
            ∑ᶠ xs ∈ listFinset p.2,
              (if p.1 + p.2 = s ∧ xs.length = (G :: Gs).length ∧ xs.sum = p.2 then
                (bulkProdSign theta p.1 p.2 : ℂ) * F p.1 *
                  (((bulkKoszulSign theta ((xs.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                    ((G :: Gs).zipWith (fun H x => H x) xs).prod)
              else 0) := by
          conv_rhs => rw [finsum_mem_finset_eq_sum]
          exact finsum_eq_sum_of_support_subset _ hsuppOuter
      _ = ∑ᶠ t ∈ sigmaFinset,
            (if t.1.1 + t.1.2 = s ∧ t.2.length = (G :: Gs).length ∧ t.2.sum = t.1.2 then
              (bulkProdSign theta t.1.1 t.1.2 : ℂ) * F t.1.1 *
                (((bulkKoszulSign theta ((t.2.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  ((G :: Gs).zipWith (fun H x => H x) t.2).prod)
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
            (if (t.1.1 :: t.2).length = (F :: G :: Gs).length ∧ (t.1.1 :: t.2).sum = s then
              ((bulkKoszulSign theta (((t.1.1 :: t.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((F :: G :: Gs).zipWith (fun H x => H x) (t.1.1 :: t.2)).prod
            else 0) := by
          refine finsum_mem_congr rfl fun t ht => ?_
          have ht1 : t.1 ∈ pairFinset := ((hsigma_mem t).mp ht).1
          have ht2 : t.2 ∈ listFinset t.1.2 := ((hsigma_mem t).mp ht).2
          obtain ⟨-, -, hsum⟩ := (hpair_mem t.1).mp ht1
          obtain ⟨hlen, -, hxsum⟩ := (hlist_mem t.1.2 t.2).mp ht2
          have hcond1 : t.1.1 + t.1.2 = s ∧ t.2.length = (G :: Gs).length ∧ t.2.sum = t.1.2 :=
            ⟨hsum, hlen, hxsum⟩
          have hcond2 : (t.1.1 :: t.2).length = (F :: G :: Gs).length ∧ (t.1.1 :: t.2).sum = s := by
            constructor
            · simp [hlen]
            · show t.1.1 + t.2.sum = s
              rw [hxsum]
              exact hsum
          rw [if_pos hcond1, if_pos hcond2, hsign t.1.1 t.2, hxsum]
          simp only [List.zipWith_cons_cons, List.prod_cons]
          ring
      _ = ∑ᶠ l ∈ sigmaFinset.image (fun t => t.1.1 :: t.2),
            (if l.length = (F :: G :: Gs).length ∧ l.sum = s then
              ((bulkKoszulSign theta ((l.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((F :: G :: Gs).zipWith (fun H x => H x) l).prod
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
            (if l.length = (F :: G :: Gs).length ∧ l.sum = s then
              ((bulkKoszulSign theta ((l.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((F :: G :: Gs).zipWith (fun H x => H x) l).prod
            else 0) := by
          symm
          rw [finsum_mem_finset_eq_sum]
          refine finsum_eq_sum_of_support_subset _ ?_
          intro l hl
          rw [Function.mem_support] at hl
          by_cases hcond : l.length = (F :: G :: Gs).length ∧ l.sum = s
          · rw [if_pos hcond] at hl
            have hprod0 : ((F :: G :: Gs).zipWith (fun H x => H x) l).prod ≠ 0 :=
              fun h0 => hl (by simp [h0])
            cases l with
            | nil =>
              simp at hcond
            | cons x xs =>
              have hFx : F x ≠ 0 := by
                have h0 : ((F :: G :: Gs).zipWith (fun H x => H x) (x :: xs)).prod =
                    F x * (((G :: Gs).zipWith (fun H x => H x) xs).prod) := by
                  simp only [List.zipWith_cons_cons, List.prod_cons]
                have h := hprod0
                rw [h0] at h
                exact (mul_ne_zero_iff.mp h).1
              have hxA : (x.1, x.2 + c) ∈ A := by
                by_contra hxnot
                exact hFx (hF x hxnot)
              have hmemA : ∀ y ∈ xs, y ∈ A := by
                have hlen2 : xs.length = (G :: Gs).length := by
                  have h1 := hcond.1
                  simp only [List.length_cons] at h1 ⊢
                  omega
                have htail0 : ((G :: Gs).zipWith (fun H x => H x) xs).prod ≠ 0 := by
                  have h0 : ((F :: G :: Gs).zipWith (fun H x => H x) (x :: xs)).prod =
                      F x * (((G :: Gs).zipWith (fun H x => H x) xs).prod) := by
                    simp only [List.zipWith_cons_cons, List.prod_cons]
                  rw [h0] at hprod0
                  exact (mul_ne_zero_iff.mp hprod0).2
                exact hmem_of_prod (G :: Gs) xs hFs' (le_of_eq hlen2) htail0
              refine Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨((x, xs.sum), xs), ?_, rfl⟩)
              apply (hsigma_mem _).mpr
              constructor
              · apply (hpair_mem _).mpr
                refine ⟨hxA, hsum_mem xs (fun y hy => hmemA y hy), ?_⟩
                show x + xs.sum = s
                exact hcond.2
              · apply (hlist_mem xs.sum xs).mpr
                refine ⟨?_, fun y hy => hmemA y hy, rfl⟩
                have h1 := hcond.1
                simp only [List.length_cons] at h1 ⊢
                omega
          · rw [if_neg hcond] at hl
            exact absurd rfl hl

end HodgeAtoms
