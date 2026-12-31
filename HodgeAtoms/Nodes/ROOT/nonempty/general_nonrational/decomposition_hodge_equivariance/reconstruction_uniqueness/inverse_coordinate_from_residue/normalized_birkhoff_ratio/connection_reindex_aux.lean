module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.api
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.ZMod.Basic

public section

open scoped Classical

namespace HodgeAtoms

/-- The Koszul sign depends only on the parities of the weights, not on the weights themselves. -/
theorem bulkKoszulSign_congr_parity {J : Type*} [LinearOrder J] {w w' : J → ℤ}
    (h : ∀ j, Odd (w j) ↔ Odd (w' j)) {m : ℕ} (ℓ : Fin m → J) :
    bulkKoszulSign w ℓ = bulkKoszulSign w' ℓ := by
  rw [bulkKoszulSign.eq_def, bulkKoszulSign.eq_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hiff : (a < b ∧ Odd (w (ℓ a)) ∧ Odd (w (ℓ b)) ∧ ℓ b < ℓ a) ↔
      (a < b ∧ Odd (w' (ℓ a)) ∧ Odd (w' (ℓ b)) ∧ ℓ b < ℓ a) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, (h (ℓ a)).mp h2, (h (ℓ b)).mp h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, (h (ℓ a)).mpr h2, (h (ℓ b)).mpr h3, h4⟩
  by_cases hc : a < b ∧ Odd (w (ℓ a)) ∧ Odd (w (ℓ b)) ∧ ℓ b < ℓ a
  · rw [if_pos hc, if_pos (hiff.mp hc)]
  · rw [if_neg hc, if_neg (fun hh => hc (hiff.mpr hh))]

/-- Sorting the multiset of `m.mapDomain e` is the image under `e` of the sorted multiset of
`m`, for an order embedding `e` between linearly ordered types. -/
theorem toMultiset_sort_mapDomain {K J : Type*} [LinearOrder K] [LinearOrder J]
    (e : K ↪o J) (m : K →₀ ℕ) :
    (Finsupp.mapDomain e m).toMultiset.sort (· ≤ ·) = (m.toMultiset.sort (· ≤ ·)).map e := by
  rw [← Finsupp.toMultiset_map]
  exact (Multiset.map_sort (f := ⇑e) (s := m.toMultiset) (r := (· ≤ ·)) (r' := (· ≤ ·))
    (fun a _ b _ => (e.le_iff_le).symm)).symm

/-- The word of sorted monomials of image blocks is the image of the word of the blocks. -/
theorem flatMap_sort_mapDomain {L K J : Type*} [AddCommGroup L] [LinearOrder K] [LinearOrder J]
    (e : K ↪o J) (blocks : List (L × (K →₀ ℕ))) :
    ((blocks.map fun x => (x.1, Finsupp.mapDomain e x.2)).flatMap
        fun x => x.2.toMultiset.sort (· ≤ ·)) =
      (blocks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).map e := by
  induction blocks with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih,
      toMultiset_sort_mapDomain]

/-- The Koszul sign of the word of the image blocks, with weight `theta'`, is the Koszul sign
of the word of the blocks, with weight `theta`, when `theta'` restricts to `theta` in parity. -/
theorem bulkKoszulSign_blocks_mapDomain {L K J : Type*} [AddCommGroup L]
    [LinearOrder K] [LinearOrder J] (ι : K ↪ J) (hι : StrictMono ι)
    (theta : K → ℤ) (theta' : J → ℤ) (hθ : ∀ k, Odd (theta' (ι k)) ↔ Odd (theta k))
    (blocks : List (L × (K →₀ ℕ))) :
    bulkKoszulSign theta'
        (((blocks.map fun x => (x.1, Finsupp.mapDomain ι x.2)).flatMap
          fun x => x.2.toMultiset.sort (· ≤ ·)).get) =
      bulkKoszulSign theta
        ((blocks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) := by
  let e : K ↪o J := OrderEmbedding.ofStrictMono ι hι
  have hew : ((blocks.map fun x => (x.1, Finsupp.mapDomain e x.2)).flatMap
        fun x => x.2.toMultiset.sort (· ≤ ·)) =
      (blocks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).map e :=
    flatMap_sort_mapDomain e blocks
  have hmap : (blocks.map fun x => (x.1, Finsupp.mapDomain e x.2)) =
      (blocks.map fun x => (x.1, Finsupp.mapDomain ι x.2)) := rfl
  rw [hmap] at hew
  rw [hew, bulkKoszulSign_map_get e theta']
  refine bulkKoszulSign_congr_parity (w := fun x => theta' (e x)) (w' := theta) ?_ _
  intro k
  show Odd (theta' ((OrderEmbedding.ofStrictMono ι hι) k)) ↔ Odd (theta k)
  have heq : (OrderEmbedding.ofStrictMono ι hι) k = ι k := rfl
  rw [heq]
  exact hθ k

/-- The weighted theta sum of an image monomial has the same parity as the weighted theta sum
of the original monomial. -/
theorem weightedParity_mapDomain {K J : Type*} [LinearOrder K] [LinearOrder J]
    {ι : K ↪ J} {theta : K → ℤ} {theta' : J → ℤ}
    (hθ : ∀ k, Odd (theta' (ι k)) ↔ Odd (theta k)) (m : K →₀ ℕ) :
    Odd ((Finsupp.mapDomain ι m).sum fun j n => (n : ℤ) * theta' j) ↔
      Odd (m.sum fun k n => (n : ℤ) * theta k) := by
  have key2 : ∀ z z' : ℤ, (Odd z ↔ Odd z') → z ≡ z' [ZMOD 2] := by
    intro z z' hz
    rw [Int.ModEq]
    by_cases h : Odd z
    · rw [Int.odd_iff.mp h, Int.odd_iff.mp (hz.mp h)]
    · have h' : ¬ Odd z' := fun hh => h (hz.mpr hh)
      have e1 : z % 2 = 0 := by
        rcases Int.even_or_odd z with he | ho
        · obtain ⟨a, ha⟩ := he; omega
        · exact absurd ho h
      have e2 : z' % 2 = 0 := by
        rcases Int.even_or_odd z' with he | ho
        · obtain ⟨a, hb⟩ := he; omega
        · exact absurd ho h'
      rw [e1, e2]
  rw [Finsupp.sum_mapDomain_index_inj ι.injective]
  have hcong : (m.sum fun a b => b * theta' (ι a)) ≡ (m.sum fun k n => (n : ℤ) * theta k) [ZMOD 2] := by
    simp only [Finsupp.sum]
    refine Int.ModEq.sum fun k _ => ?_
    exact Int.ModEq.mul (Int.ModEq.refl _) (key2 (theta' (ι k)) (theta k) (hθ k))
  rw [Int.ModEq] at hcong
  rw [Int.odd_iff, Int.odd_iff, hcong]

/-- The sign of a term of the star product is unchanged when every block monomial is replaced by
its image under an increasing map on the variables that preserves the parities of the weights. -/
theorem bulkStarFamilySign_mapDomain {L K J N : Type*} [AddCommGroup L]
    [LinearOrder K] [LinearOrder J] [LinearOrder N]
    (ι : K ↪ J) (hι : StrictMono ι) (theta : K → ℤ) (theta' : J → ℤ)
    (hθ : ∀ k, Odd (theta' (ι k)) ↔ Odd (theta k))
    {t t' : ℤ} (ht : Odd t' ↔ Odd t) (deg : N → ℕ)
    (ψ χ : L × (K →₀ ℕ)) (Λ : List (L × (K →₀ ℕ))) (P : N →₀ ℕ) :
    bulkStarFamilySign theta' t' deg
        (ψ.1, Finsupp.mapDomain ι ψ.2) (χ.1, Finsupp.mapDomain ι χ.2)
        (Λ.map fun y => (y.1, Finsupp.mapDomain ι y.2)) P =
      bulkStarFamilySign theta t deg ψ χ Λ P := by
  let e : K ↪o J := OrderEmbedding.ofStrictMono ι hι
  have hflat : ((ψ.1, Finsupp.mapDomain e ψ.2) :: (χ.1, Finsupp.mapDomain e χ.2) ::
        Λ.map fun y => (y.1, Finsupp.mapDomain e y.2)) =
      (ψ :: χ :: Λ).map fun x => (x.1, Finsupp.mapDomain e x.2) := by
    rfl
  have hsignIn : bulkStarSignIn theta' (ψ.1, Finsupp.mapDomain e ψ.2) (χ.1, Finsupp.mapDomain e χ.2)
        (Λ.map fun y => (y.1, Finsupp.mapDomain e y.2)) = bulkStarSignIn theta ψ χ Λ := by
    rw [bulkStarSignIn_def, bulkStarSignIn_def, hflat,
      flatMap_sort_mapDomain e (ψ :: χ :: Λ), bulkKoszulSign_map_get e theta']
    congr 1
    refine bulkKoszulSign_congr_parity (w := fun x => theta' (e x)) (w' := theta) ?_ _
    intro k
    show Odd (theta' ((OrderEmbedding.ofStrictMono ι hι) k)) ↔ Odd (theta k)
    have heq : (OrderEmbedding.ofStrictMono ι hι) k = ι k := rfl
    rw [heq]
    exact hθ k
  have hc : ∀ μ : K →₀ ℕ,
      (((if Odd t' ∧ Odd ((Finsupp.mapDomain e μ).sum fun j n => (n : ℤ) * theta' j) then -1 else 1 : ℤ) :
          ℂ)) =
        (((if Odd t ∧ Odd (μ.sum fun k n => (n : ℤ) * theta k) then -1 else 1 : ℤ) : ℂ)) := by
    intro μ
    by_cases h1 : Odd t' ∧ Odd ((Finsupp.mapDomain e μ).sum fun j n => (n : ℤ) * theta' j)
    · have h1' : Odd t ∧ Odd (μ.sum fun k n => (n : ℤ) * theta k) :=
        ⟨ht.mp h1.1, (weightedParity_mapDomain hθ μ).mp h1.2⟩
      rw [if_pos h1, if_pos h1']
    · have h1' : ¬ (Odd t ∧ Odd (μ.sum fun k n => (n : ℤ) * theta k)) := fun h =>
        h1 ⟨ht.mpr h.1, (weightedParity_mapDomain hθ μ).mpr h.2⟩
      rw [if_neg h1, if_neg h1']
  have hcΛ : (Λ.map fun y => (y.1, Finsupp.mapDomain e y.2)).map
        (fun y => (((if Odd t' ∧ Odd (y.2.sum fun j n => (n : ℤ) * theta' j) then -1 else 1 : ℤ) : ℂ))) =
      Λ.map fun y =>
        (((if Odd t ∧ Odd (y.2.sum fun k n => (n : ℤ) * theta k) then -1 else 1 : ℤ) : ℂ)) := by
    rw [List.map_map]
    refine List.map_congr_left fun y _ => ?_
    exact hc y.2
  have hpow : (if Odd t' then
        bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P else 0) =
      (if Odd t then
        bulkOddExp (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) P else 0) := by
    by_cases ho : Odd t'
    · rw [if_pos ho, if_pos (ht.mp ho)]
    · rw [if_neg ho, if_neg (fun h => ho (ht.mpr h))]
  rw [bulkStarFamilySign_def, bulkStarFamilySign_def]
  dsimp only
  have hsignIn' : bulkStarSignIn theta' (ψ.1, Finsupp.mapDomain ι ψ.2)
      (χ.1, Finsupp.mapDomain ι χ.2)
      (Λ.map fun y => (y.1, Finsupp.mapDomain ι y.2)) = bulkStarSignIn theta ψ χ Λ :=
    hsignIn
  have hc' : ∀ μ : K →₀ ℕ,
      (((if Odd t' ∧ Odd ((Finsupp.mapDomain ι μ).sum fun j n => (n : ℤ) * theta' j) then -1 else 1 : ℤ) :
          ℂ)) =
        (((if Odd t ∧ Odd (μ.sum fun k n => (n : ℤ) * theta k) then -1 else 1 : ℤ) : ℂ)) :=
    hc
  have hcΛ' : (Λ.map fun y => (y.1, Finsupp.mapDomain ι y.2)).map
        (fun y => (((if Odd t' ∧ Odd (y.2.sum fun j n => (n : ℤ) * theta' j) then -1 else 1 : ℤ) : ℂ))) =
      Λ.map fun y =>
        (((if Odd t ∧ Odd (y.2.sum fun k n => (n : ℤ) * theta k) then -1 else 1 : ℤ) : ℂ)) :=
    hcΛ
  rw [hsignIn', hc' ψ.2, hcΛ', hpow]

/-- A monomial in the image variables repeats an odd variable exactly when the original monomial
does. -/
theorem repeated_odd_mapDomain {K J : Type*} [LinearOrder K] [LinearOrder J]
    (ι : K ↪ J) (theta : K → ℤ) (theta' : J → ℤ)
    (hθ : ∀ k, Odd (theta' (ι k)) ↔ Odd (theta k)) (m : K →₀ ℕ) :
    (∃ j', Odd (theta' j') ∧ 1 < Finsupp.mapDomain ι m j') ↔
      (∃ j, Odd (theta j) ∧ 1 < m j) := by
  constructor
  · rintro ⟨j', hj', hlt⟩
    have hmem : j' ∈ (Finsupp.mapDomain ι m).support :=
      Finsupp.mem_support_iff.mpr (by omega)
    rw [Finsupp.support_mapDomain_embedding ι m, Finset.mem_map] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    exact ⟨j, (hθ j).mp hj', by rwa [Finsupp.mapDomain_apply_of_injective ι.injective] at hlt⟩
  · rintro ⟨j, hj, hlt⟩
    exact ⟨ι j, (hθ j).mpr hj, by rwa [Finsupp.mapDomain_apply_of_injective ι.injective]⟩

/-- The left Fourier coefficient at an image monomial is the coefficient at the original
monomial. -/
theorem fourierLeftBulkCoefficient_mapDomain {K J : Type*} [LinearOrder K] [LinearOrder J]
    (ι : K ↪ J) (hι : StrictMono ι) (theta : K → ℤ) (theta' : J → ℤ)
    (hθ : ∀ k, Odd (theta' (ι k)) ↔ Odd (theta k)) (a : K) (m : K →₀ ℕ) :
    fourierLeftBulkCoefficient theta' (ι a) (Finsupp.mapDomain ι m) =
      fourierLeftBulkCoefficient theta a m := by
  have hsum : (Finsupp.mapDomain ι m).sum
        (fun i n => if i < ι a ∧ Odd (theta' i) then n else 0) =
      m.sum (fun k n => if k < a ∧ Odd (theta k) then n else 0) := by
    rw [Finsupp.sum_mapDomain_index_inj ι.injective]
    refine Finsupp.sum_congr fun k _ => ?_
    by_cases h1 : Odd (theta k)
    · have h1' : Odd (theta' (ι k)) := (hθ k).mpr h1
      by_cases h2 : k < a
      · rw [if_pos (show k < a ∧ Odd (theta k) from ⟨h2, h1⟩),
          if_pos (show ι k < ι a ∧ Odd (theta' (ι k)) from ⟨(hι.lt_iff_lt).mpr h2, h1'⟩)]
      · rw [if_neg (show ¬ (k < a ∧ Odd (theta k)) from fun h => h2 h.1),
          if_neg (show ¬ (ι k < ι a ∧ Odd (theta' (ι k))) from fun h => h2 ((hι.lt_iff_lt).mp h.1))]
    · rw [if_neg (show ¬ (k < a ∧ Odd (theta k)) from fun h => h1 h.2),
        if_neg (show ¬ (ι k < ι a ∧ Odd (theta' (ι k))) from fun h => h1 ((hθ k).mp h.2))]
  have hcond :
      (∃ i, Odd (theta' i) ∧ 1 < Finsupp.mapDomain ι m i + Finsupp.single (ι a) 1 i) ↔
        (∃ i, Odd (theta i) ∧ 1 < m i + Finsupp.single a 1 i) := by
    constructor
    · rintro ⟨i, hi, hlt⟩
      have hsupp : i ∈ (Finsupp.mapDomain ι (m + Finsupp.single a 1)).support := by
        rw [Finsupp.mem_support_iff]
        have hval : (Finsupp.mapDomain ι (m + Finsupp.single a 1)) i =
            Finsupp.mapDomain ι m i + Finsupp.single (ι a) 1 i := by
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply]
        rw [hval]
        omega
      rw [Finsupp.support_mapDomain_embedding ι (m + Finsupp.single a 1), Finset.mem_map] at hsupp
      obtain ⟨k, -, rfl⟩ := hsupp
      have heq : Finsupp.mapDomain ι m (ι k) + Finsupp.single (ι a) 1 (ι k) =
          m k + Finsupp.single a 1 k := by
        rw [Finsupp.mapDomain_apply_of_injective ι.injective]
        by_cases hka : k = a
        · subst hka
          simp
        · have h1 : (ι k ≠ ι a) := fun h => hka (ι.injective h)
          simp [Ne.symm h1, hka]
      exact ⟨k, (hθ k).mp hi, by rwa [heq] at hlt⟩
    · rintro ⟨k, hk, hlt⟩
      refine ⟨ι k, (hθ k).mpr hk, ?_⟩
      have heq : Finsupp.mapDomain ι m (ι k) + Finsupp.single (ι a) 1 (ι k) =
          m k + Finsupp.single a 1 k := by
        rw [Finsupp.mapDomain_apply_of_injective ι.injective]
        by_cases hka : k = a
        · subst hka
          simp
        · have h1 : (ι k ≠ ι a) := fun h => hka (ι.injective h)
          simp [Ne.symm h1, hka]
      rwa [heq]
  rw [fourierLeftBulkCoefficient_def, fourierLeftBulkCoefficient_def, hsum,
    Finsupp.mapDomain_apply_of_injective ι.injective m a]
  by_cases hc : ∃ i, Odd (theta' i) ∧
      1 < Finsupp.mapDomain ι m i + Finsupp.single (ι a) 1 i
  · rw [if_pos hc, if_pos (hcond.mp hc)]
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]
    by_cases ho : Odd (theta' (ι a))
    · rw [if_pos ho, if_pos ((hθ a).mp ho)]
    · rw [if_neg ho, if_neg (fun h => ho ((hθ a).mpr h))]

end HodgeAtoms
