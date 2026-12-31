module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.expand_shift
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis_words
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

public section

open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

/-- The sorting sign of a list of blocks. -/
local notation "sgn[" θ ", " bl "]" =>
  ((bulkKoszulSign θ (List.get (List.flatMap (fun x => Multiset.sort (Finsupp.toMultiset (Prod.snd x)) (· ≤ ·)) bl)) : ℤ) : ℂ)

/-- Two blocks may be merged: the sorting sign of the list with the merged block, times the sign of
the product of the two blocks, is the sorting sign of the whole list. -/
theorem bulkKoszulSign_merge {L J : Type*} [AddCommGroup L] [LinearOrder J] (θ : J → ℤ)
    (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) :
    sgn[θ, (ψ + φ) :: Λ] * (bulkProdSign θ ψ φ : ℂ) = sgn[θ, ψ :: φ :: Λ] := by
  have h1 : ∀ x : L × (J →₀ ℕ), (-1 : ℂ) ^ bulkPairsExp θ [x] = 1 := by
    intro x
    rw [← bulkKoszulSign_blocks_eq, List.flatMap_singleton, bulkKoszulSign_sort_get, Int.cast_one]
  have e1 : bulkPairsExp θ ((ψ + φ) :: Λ) = bulkPairsExp θ [ψ + φ] + bulkPairsExp θ Λ +
      bulkCrossExp θ (ψ + φ).2 Λ.sum.2 := by
    have h := bulkPairsExp_append θ [ψ + φ] Λ
    rwa [List.sum_singleton] at h
  have e2 : bulkPairsExp θ (ψ :: φ :: Λ) = bulkPairsExp θ [ψ] + bulkPairsExp θ [φ] +
      bulkCrossExp θ ψ.2 φ.2 + bulkPairsExp θ Λ + bulkCrossExp θ (ψ + φ).2 Λ.sum.2 := by
    have h := bulkPairsExp_append θ [ψ, φ] Λ
    have h' := bulkPairsExp_append θ [ψ] [φ]
    rw [List.sum_singleton, List.sum_singleton] at h'
    rw [show ([ψ, φ] : List (L × (J →₀ ℕ))) = [ψ] ++ [φ] from rfl, h', List.sum_append,
      List.sum_singleton, List.sum_singleton] at h
    exact h
  rw [bulkKoszulSign_blocks_eq, bulkKoszulSign_blocks_eq, bulkProdSign_eq, e1, e2]
  push_cast
  simp only [pow_add, h1]
  ring

section

variable {L J I D : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (a : J)

/-- The derivative signs of the background blocks are the sign of the passage past the odd letters,
if every block has the parity of its letter. -/
theorem bulkDerivSign_prod_letters (ϑ : I → ℤ) (x : I → L × (J →₀ ℕ) → ℂ)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (Λ : List (L × (J →₀ ℕ))) (P : I →₀ ℕ) (hlen : (P.toMultiset.sort (· ≤ ·)).length = Λ.length)
    (h0 : ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p => x p.2 p.1).prod ≠ 0) :
    (Λ.map fun y => ((bulkDerivSign θ a y.2 : ℤ) : ℂ)).prod *
      (-1 : ℂ) ^ (if Odd (θ a) then bulkOddExp ϑ P else 0) = 1 := by
  rw [bulkDerivSign_prod_list, ← pow_add]
  by_cases ha : Odd (θ a)
  swap
  · rw [if_neg ha, if_neg ha, add_zero, pow_zero]
  rw [if_pos ha, if_pos ha]
  have key : ∀ (Λ : List (L × (J →₀ ℕ))) (w : List I), w.length = Λ.length →
      ((Λ.zip w).map fun p => x p.2 p.1).prod ≠ 0 →
      ((bulkOddExp θ Λ.sum.2 : ℕ) : ZMod 2) = ((w.countP fun i => decide (Odd (ϑ i)) : ℕ) : ZMod 2) := by
    intro Λ
    induction Λ with
    | nil =>
      intro w hw _
      rw [List.length_nil, List.length_eq_zero_iff] at hw
      rw [hw, List.countP_nil, List.sum_nil, Prod.snd_zero, bulkOddExp_def, Finsupp.sum_zero_index]
    | cons y Λ ih =>
      intro w hw hne
      cases w with
      | nil => exact absurd hw (by simp)
      | cons i w =>
        rw [List.zip_cons_cons, List.map_cons, List.prod_cons] at hne
        have h1 := hpar i y (left_ne_zero_of_mul hne)
        have h2 := ih w (by simpa using hw) (right_ne_zero_of_mul hne)
        rw [List.sum_cons, Prod.snd_add, bulkOddExp_add, List.countP_cons, Nat.cast_add, h2,
          Nat.cast_add, add_comm]
        congr 1
        by_cases hi : Odd (ϑ i)
        · rw [if_pos (by simpa using hi), Nat.cast_one]
          exact (ZMod.natCast_eq_one_iff_odd).mpr (h1.mpr hi)
        · rw [if_neg (by simpa using hi), Nat.cast_zero]
          exact (ZMod.natCast_eq_zero_iff_even).mpr (Nat.not_odd_iff_even.mp fun h => hi (h1.mp h))
  have h2 : ((bulkOddExp ϑ P : ℕ) : ZMod 2) =
      (((P.toMultiset.sort (· ≤ ·)).countP fun i => decide (Odd (ϑ i)) : ℕ) : ZMod 2) := by
    rw [bulkCountP_toFinsupp, Multiset.sort_eq, Finsupp.toMultiset_toFinsupp, bulkOddExp_def]
    simp only [decide_eq_true_eq]
  have h3 : ((bulkOddExp θ Λ.sum.2 + bulkOddExp ϑ P : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
    rw [Nat.cast_add, key Λ _ hlen h0, ← h2, CharTwo.add_self_eq_zero, Nat.cast_zero]
  rw [bulkNegOnePow_eq_of_cast_eq h3, pow_zero]

omit [LinearOrder J] [LinearOrder I] in
/-- If the product of the values of the letters on their blocks is not zero, every block is a nonzero
element of the support. -/
theorem bulkZip_ne_zero_mem (x : I → L × (J →₀ ℕ) → ℂ) (hx : ∀ i s, s ∉ A → x i s = 0)
    (hx0 : ∀ i, x i 0 = 0) (Λ : List (L × (J →₀ ℕ))) (w : List I) (hlen : w.length = Λ.length)
    (h : ((Λ.zip w).map fun p => x p.2 p.1).prod ≠ 0) : ∀ y ∈ Λ, y ∈ A ∧ y ≠ 0 := by
  intro s hs
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hs
  have hn' : n < w.length := hlen ▸ hn
  have hmem : (Λ[n], w[n]) ∈ Λ.zip w := by
    rw [List.mem_iff_getElem]
    exact ⟨n, by rw [List.length_zip]; exact lt_min hn hn', List.getElem_zip⟩
  have h3 : x w[n] Λ[n] ≠ 0 := fun h3 => h (List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem, h3⟩))
  exact ⟨by_contra fun h => h3 (hx _ _ h), fun h => h3 (by rw [h, hx0])⟩

variable [Fintype I] (e : D → L)

include hA in
/-- For a fixed total index there are finitely many decompositions into a class, a monomial of
letters, two blocks and a list of nonzero background blocks. -/
theorem bulkStarBlocks_finite (c : J →₀ ℕ) (hfib : ∀ l : L, {d | e d = l}.Finite) (he : ∀ d, (e d, 0) ∈ A)
    (l : L) (m : J →₀ ℕ) :
    {q : (D × (I →₀ ℕ)) × ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ))) |
      ((e q.1.1, 0) + q.2.1 + q.2.2.1 + q.2.2.2.sum = (l, m) ∧
        (q.1.2.toMultiset.sort (· ≤ ·)).length = q.2.2.2.length) ∧
      q.2.1 ∈ A ∧ (q.2.2.1.1, q.2.2.1.2 + c) ∈ A ∧
      ∀ y ∈ q.2.2.2, y ∈ A ∧ y ≠ 0}.Finite := by
  let s : L × (J →₀ ℕ) := (l, m + c)
  let F1 : Set (L × (J →₀ ℕ)) := {x | x ∈ A ∧ ∃ y ∈ A, x + y = s}
  have hF1 : F1.Finite := ((bulkPairFinite A hA s).image Prod.fst).subset
    fun x ⟨hx, y, hy, hxy⟩ => ⟨(x, y), ⟨hxy, hx, hy⟩, rfl⟩
  let sh : L × (J →₀ ℕ) → L × (J →₀ ℕ) := fun x => (x.1, x.2 + c)
  have hsh : Function.Injective sh := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (add_right_cancel h2)
  let D0 : Set D := {d | (e d, (0 : J →₀ ℕ)) ∈ F1}
  have hD0 : D0.Finite := by
    refine ((hF1.image Prod.fst).biUnion fun l _ => hfib l).subset fun d hd => ?_
    exact Set.mem_biUnion (Set.mem_image_of_mem Prod.fst hd) rfl
  let L0 : Set (List (L × (J →₀ ℕ))) :=
    ⋃ r ∈ F1, {fs | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = r}
  have hL0 : L0.Finite := hF1.biUnion fun r hr => hA r hr.1
  let P0 : Set (I →₀ ℕ) := ⋃ fs ∈ L0, (bulkMonomials I fs.length : Set (I →₀ ℕ))
  have hP0 : P0.Finite := hL0.biUnion fun fs _ => Finset.finite_toSet _
  refine ((hD0.prod hP0).prod (hF1.prod ((hF1.preimage hsh.injOn).prod hL0))).subset ?_
  rintro ⟨⟨d, P⟩, ψ, φ, Λ⟩ ⟨⟨hsum, hlen⟩, hψ, hφ, hΛ⟩
  have hΛA : Λ.sum ∈ A := bulkListSum_mem_of_mem A Λ fun y hy => (hΛ y hy).1
  have hφ' : sh φ ∈ A := hφ
  have hs : (e d, 0) + ψ + sh φ + Λ.sum = s := by
    have h1 : sh φ = φ + (0, c) := Prod.ext (add_zero _).symm rfl
    have h2 : s = (l, m) + (0, c) := Prod.ext (add_zero _).symm rfl
    rw [h1, h2, ← hsum]
    abel
  have m1 : (e d, (0 : J →₀ ℕ)) ∈ F1 :=
    ⟨he d, ψ + sh φ + Λ.sum, A.add_mem (A.add_mem hψ hφ') hΛA, by rw [← hs]; abel⟩
  have m2 : ψ ∈ F1 :=
    ⟨hψ, (e d, 0) + sh φ + Λ.sum, A.add_mem (A.add_mem (he d) hφ') hΛA, by rw [← hs]; abel⟩
  have m3 : sh φ ∈ F1 :=
    ⟨hφ', (e d, 0) + ψ + Λ.sum, A.add_mem (A.add_mem (he d) hψ) hΛA, by rw [← hs]; abel⟩
  have m4 : Λ ∈ L0 := Set.mem_biUnion (x := Λ.sum)
    ⟨hΛA, (e d, 0) + ψ + sh φ, A.add_mem (A.add_mem (he d) hψ) hφ', by rw [← hs]; abel⟩ ⟨hΛ, rfl⟩
  refine ⟨⟨m1, Set.mem_biUnion m4 ?_⟩, m2, m3, m4⟩
  refine Finset.mem_coe.mpr ((mem_bulkMonomials _ _).mpr ?_)
  rw [Multiset.length_toList, ← hlen, Multiset.length_sort]

variable [Zero D] (χ : D → ℂ) (x : I → L × (J →₀ ℕ) → ℂ)

local notation "𝒳[" c "]" => bulkClassMonomial θ A hA c e χ x

/-- The coefficient of a product of two lifted families and a class monomial, as the sum over all
decompositions into blocks. -/
theorem bulkStarTerm_coeff (c : J →₀ ℕ) (n : ℕ) (hfib : ∀ l : L, {d | e d = l}.Finite) (he : ∀ d, (e d, 0) ∈ A)
    (hx : ∀ i s, s ∉ A → x i s = 0) (hx0 : ∀ i, x i 0 = 0) (u y : L × (J →₀ ℕ) → ℂ)
    (hu : ∀ s, s ∉ A → u s = 0) (hy : ∀ s, (s.1, s.2 + n • c) ∉ A → y s = 0)
    (d : D) (P : I →₀ ℕ) (l : L) (m : J →₀ ℕ) (hm : ∀ j, Odd (θ j) → m j ≤ 1) :
    (bulkLift θ A hA c 0 u * bulkLift θ A hA c n y * 𝒳[c] (d, P)).coeff ((l, n), m) =
      ∑ᶠ r : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)),
        if (e d, 0) + r.1 + r.2.1 + r.2.2.sum = (l, m) ∧
            (P.toMultiset.sort (· ≤ ·)).length = r.2.2.length then
          χ d * (sgn[θ, r.1 :: r.2.1 :: r.2.2] * (u r.1 * y r.2.1) *
            ((r.2.2.zip (P.toMultiset.sort (· ≤ ·))).map fun p => x p.2 p.1).prod)
        else 0 := by
  let X := L × (J →₀ ℕ)
  let w : List I := P.toMultiset.sort (· ≤ ·)
  let F : X → ℂ := bulkFamilyProd θ u y
  have hu' : ∀ s : X, (s.1, s.2 + 0 • c) ∉ A → u s = 0 := by
    intro s hs
    rw [zero_smul, add_zero] at hs
    exact hu s hs
  have hF : ∀ s : X, (s.1, s.2 + n • c) ∉ A → F s = 0 := by
    intro s hs
    refine bulkFamilyProd_support θ A c 0 n u y hu' hy s ?_
    rwa [zero_add]
  have hw : ∀ G ∈ w.map x, ∀ s, s ∉ A → G s = 0 := by
    intro G hG s hs
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hG
    exact hx j s hs
  -- the summand after the head block has been split
  let g : (X × List X) × (X × X) → ℂ := fun q =>
    if q.2.1 + q.2.2 = q.1.1 ∧ w.length = q.1.2.length ∧ q.1.1 + q.1.2.sum = (l - e d, m) then
      χ d * (sgn[θ, q.1.1 :: q.1.2] * ((bulkProdSign θ q.2.1 q.2.2 : ℂ) * u q.2.1 * y q.2.2) *
        ((q.1.2.zip w).map fun p => x p.2 p.1).prod) else 0
  let j : X × X × List X → (X × List X) × (X × X) := fun r => ((r.1 + r.2.1, r.2.2), (r.1, r.2.1))
  have hj : Function.Injective j := by
    rintro ⟨r1, r2, r3⟩ ⟨r1', r2', r3'⟩ h
    have h1 : r1 = r1' := congrArg (fun q => q.2.1) h
    have h2 : r2 = r2' := congrArg (fun q => q.2.2) h
    have h3 : r3 = r3' := congrArg (fun q => q.1.2) h
    rw [h1, h2, h3]
  have hzip : ∀ Λ : List X, ((w.map x).zipWith (fun G s => G s) Λ).prod =
      ((Λ.zip w).map fun p => x p.2 p.1).prod := by
    intro Λ
    congr 1
    rw [List.zipWith_map_left, List.zip, List.map_zipWith, List.zipWith_comm]
  have hidx : ∀ r : X × X × List X, r.1 + r.2.1 + r.2.2.sum = (l - e d, m) ↔
      (e d, 0) + r.1 + r.2.1 + r.2.2.sum = (l, m) := by
    intro r
    have h1 : ((l, m) : X) = (e d, 0) + (l - e d, m) :=
      Prod.ext (add_sub_cancel (e d) l).symm (zero_add m).symm
    rw [h1, add_assoc, add_assoc (e d, 0) r.1, add_assoc (e d, (0 : J →₀ ℕ)), add_right_inj, add_assoc]
  have hgsupp : ∀ q, g q ≠ 0 → ∃ r, j r = q := by
    rintro ⟨⟨φ0, Λ⟩, ψ, φ⟩ hq
    have h1 : ψ + φ = φ0 := by
      by_contra h1
      exact hq (if_neg fun h => h1 h.1)
    exact ⟨(ψ, φ, Λ), by show ((ψ + φ, Λ), (ψ, φ)) = _; rw [h1]⟩
  have hgfin : (Function.support g).Finite := by
    refine (((bulkStarBlocks_finite A hA e (n • c) hfib he l m).preimage (f := fun r => ((d, P), r))
      (fun r _ r' _ h => congrArg Prod.snd h)).image j).subset fun q hq => ?_
    obtain ⟨r, rfl⟩ := hgsupp q hq
    refine ⟨r, ?_, rfl⟩
    have hc : r.1 + r.2.1 = r.1 + r.2.1 ∧ w.length = r.2.2.length ∧
        r.1 + r.2.1 + r.2.2.sum = (l - e d, m) := by
      by_contra hc
      exact hq (if_neg hc)
    have hval : χ d * (sgn[θ, (r.1 + r.2.1) :: r.2.2] *
        ((bulkProdSign θ r.1 r.2.1 : ℂ) * u r.1 * y r.2.1) *
        ((r.2.2.zip w).map fun p => x p.2 p.1).prod) ≠ 0 := by
      intro h0
      exact hq ((if_pos hc).trans h0)
    have h1 := right_ne_zero_of_mul hval
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h1)
    refine ⟨⟨(hidx r).mp hc.2.2, hc.2.1⟩, ?_, ?_, ?_⟩
    · by_contra h
      exact h2 (by rw [hu _ h, mul_zero, zero_mul])
    · by_contra h
      exact h2 (by rw [hy _ h, mul_zero])
    · exact bulkZip_ne_zero_mem A x hx hx0 r.2.2 w hc.2.1 (right_ne_zero_of_mul h1)
  have e0 : bulkLift θ A hA c 0 u * bulkLift θ A hA c n y = bulkLift θ A hA c n F := by
    rw [bulkLift_mul θ A hA c 0 n u y hu' hy, zero_add]
  rw [e0, ← bulkGrouped_coeff_shift θ A hA e χ x c n he hx F hF d P l m hm,
    bulkFamilyProdList_expand_head_shifted θ A hA (n • c) F hF _ hw,
    finsum_eq_finsum_comp_of_support (fun q : X × List X => q.1 :: q.2)
      (fun q q' h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2) _ (fun bl hbl => ?_),
    ← smul_eq_mul, smul_finsum]
  swap
  · cases bl with
    | nil => exact absurd (if_neg fun h => by simpa using h.1) hbl
    | cons s bl => exact ⟨(s, bl), rfl⟩
  have e1 : ∀ q : X × List X, χ d • (if (q.1 :: q.2).length = (F :: w.map x).length ∧
        (q.1 :: q.2).sum = (l - e d, m) then
        sgn[θ, q.1 :: q.2] * ((F :: w.map x).zipWith (fun G s => G s) (q.1 :: q.2)).prod else 0) =
      ∑ᶠ p : X × X, g (q, p) := by
    intro q
    by_cases hc : w.length = q.2.length ∧ q.1 + q.2.sum = (l - e d, m)
    · rw [if_pos ⟨by rw [List.length_cons, List.length_cons, List.length_map, hc.1],
        by rw [List.sum_cons]; exact hc.2⟩, List.zipWith_cons_cons, List.prod_cons, hzip,
        show F q.1 = _ from bulkFamilyProd_def θ u y q.1]
      have h1 : ∀ p : X × X, g (q, p) = (χ d * (sgn[θ, q.1 :: q.2] *
          ((q.2.zip w).map fun p => x p.2 p.1).prod)) •
          (if p.1 + p.2 = q.1 then (bulkProdSign θ p.1 p.2 : ℂ) * u p.1 * y p.2 else 0) := by
        intro p
        by_cases hp : p.1 + p.2 = q.1
        · refine (if_pos ⟨hp, hc⟩).trans ?_
          rw [if_pos hp, smul_eq_mul]
          ring
        · refine (if_neg fun h => hp h.1).trans ?_
          rw [if_neg hp, smul_zero]
      rw [finsum_congr h1, ← smul_finsum, smul_eq_mul, smul_eq_mul]
      ring
    · rw [if_neg, smul_zero]
      · exact (finsum_eq_zero_of_forall_eq_zero fun p => if_neg fun h => hc h.2).symm
      · intro h
        refine hc ⟨?_, by rw [← List.sum_cons]; exact h.2⟩
        have h2 := h.1
        rw [List.length_cons, List.length_cons, List.length_map] at h2
        exact (Nat.succ_injective h2).symm
  rw [finsum_congr e1, ← finsum_curry g hgfin, finsum_eq_finsum_comp_of_support j hj g hgsupp]
  refine finsum_congr fun r => ?_
  by_cases hc : (e d, 0) + r.1 + r.2.1 + r.2.2.sum = (l, m) ∧ w.length = r.2.2.length
  · rw [if_pos hc]
    refine (if_pos ⟨rfl, hc.2, (hidx r).mpr hc.1⟩).trans ?_
    show χ d * (sgn[θ, (r.1 + r.2.1) :: r.2.2] *
      ((bulkProdSign θ r.1 r.2.1 : ℂ) * u r.1 * y r.2.1) * _) = _
    rw [← bulkKoszulSign_merge θ r.1 r.2.1 r.2.2]
    ring
  · rw [if_neg hc]
    exact if_neg fun h => hc ⟨(hidx r).mp h.2.2, h.2.1⟩

end

end HodgeAtoms
