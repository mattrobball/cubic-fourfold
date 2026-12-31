module

public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import all HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import Mathlib.Data.Multiset.Sort
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

public section

namespace HodgeAtoms

/-- The Koszul sign of the sorted word of a bulk monomial, preceded by the empty word, is `1`. -/
private theorem bulkKoszulSign_sorted {J : Type} [LinearOrder J] (bulk : J → ℤ) (m : J →₀ ℕ)
    (word : List J) (hword : word = (0 : J →₀ ℕ).toMultiset.sort ++ m.toMultiset.sort) :
    bulkKoszulSign bulk word.get = 1 := by
  have hs : word = m.toMultiset.sort := by
    rw [hword, map_zero, Multiset.sort_zero, List.nil_append]
  refine bulkKoszulSign_of_monotone bulk _ (List.pairwise_iff_get.mp ?_)
  rw [hs]
  exact Multiset.pairwise_sort _ _

open scoped Classical in
/-- The scalar `1`, placed at the zero lattice exponent and the empty bulk monomial, acts as the
identity on every series that vanishes on repeated odd bulk variables. -/
theorem fourierChamberScalarAction_one {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (v : L → (J →₀ ℕ) → Polynomial H)
    (hv : ∀ l m, (∃ j, Odd (bulk j) ∧ 1 < m j) → v l m = 0) :
    FourierChamberScalarAction bulk (fun l m => if l = 0 ∧ m = 0 then 1 else 0) v v := by
  intro l m term
  have hzero : ∀ t, t ≠ ((0, 0), (l, m)) → term t = 0 := by
    rintro ⟨⟨l₁, m₁⟩, ⟨l₂, m₂⟩⟩ ht
    by_cases h1 : l₁ = 0 ∧ m₁ = 0
    · obtain ⟨rfl, rfl⟩ := h1
      refine if_neg fun hc => ht ?_
      obtain ⟨hl, hm, -⟩ := hc
      exact Prod.ext rfl (Prod.ext ((zero_add _).symm.trans hl) ((zero_add _).symm.trans hm))
    · simp only [term, if_neg h1, Polynomial.map_zero, zero_mul, smul_zero, ite_self]
  have hone : term ((0, 0), (l, m)) = v l m := by
    by_cases hodd : ∀ j, Odd (bulk j) → m j ≤ 1
    · refine (if_pos ⟨zero_add l, zero_add m, hodd⟩).trans ?_
      dsimp only
      rw [bulkKoszulSign_sorted bulk m _ rfl, one_smul, if_pos ⟨rfl, rfl⟩, Polynomial.map_one,
        one_mul]
    · refine (if_neg fun hc => hodd hc.2.2).trans (hv l m ?_).symm
      push_neg at hodd
      exact hodd
  refine ⟨(Set.finite_singleton ((0, 0), (l, m))).subset fun t ht => ?_, ?_⟩
  · by_contra hne
    exact ht (hzero t hne)
  · exact ((finsum_eq_single term _ hzero).trans hone).symm

/-- The Koszul sign of the sorted word of a bulk monomial followed by the empty
word is `1`. -/
theorem fourierChamberScalarBasis_bulkKoszulSign_sorted {J : Type} [LinearOrder J]
    (bulk : J → ℤ) (m : J →₀ ℕ) :
    bulkKoszulSign bulk (m.toMultiset.sort ++ (0 : J →₀ ℕ).toMultiset.sort).get = 1 := by
  refine bulkKoszulSign_sorted bulk m _ ?_
  rw [map_zero, Multiset.sort_zero, List.nil_append, List.append_nil]

/-- The chamber scalar action vanishes at every target whose second lattice
coordinate is nonzero, when scalar and input are supported at second
coordinate zero. -/
theorem fourierChamberScalarBasis_action_apply_eq_zero_of_snd_ne_zero
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {theta : J → ℤ}
    {s : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a v : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (hs : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → s x m = 0)
    (ha : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → a x m = 0)
    (hact : FourierChamberScalarAction theta s a v)
    {l : L} {k : ℤ} (hk : k ≠ 0) (m : J →₀ ℕ) :
    v (l, k) m = 0 := by
  have h2 := (hact (l, k) m).2
  dsimp only at h2
  rw [h2]
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩
  dsimp only
  by_cases hcond : x1 + x2 = (l, k) ∧ m1 + m2 = m ∧ ∀ j, Odd (theta j) → m j ≤ 1
  · rw [if_pos hcond]
    have hsnd : x1.2 + x2.2 = k := congrArg Prod.snd hcond.1
    by_cases h1 : x1.2 ≠ 0
    · rw [hs x1 m1 (Or.inl h1)]
      simp
    · have h2ne : x2.2 ≠ 0 := by
        intro h20
        apply hk
        rw [← hsnd, h20]
        simp [show x1.2 = 0 from not_not.mp h1]
      rw [ha x2 m2 (Or.inl h2ne)]
      simp
  · rw [if_neg hcond]

/-- The chamber scalar action vanishes outside the chamber, when scalar and
input are supported in the chamber at second coordinate zero. -/
theorem fourierChamberScalarBasis_action_apply_eq_zero_of_not_mem
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {theta : J → ℤ}
    {s : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a v : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (hs : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → s x m = 0)
    (ha : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → a x m = 0)
    (hact : FourierChamberScalarAction theta s a v)
    {l : L} (hl : l ∉ C) (m : J →₀ ℕ) :
    v (l, 0) m = 0 := by
  have h2 := (hact (l, 0) m).2
  dsimp only at h2
  rw [h2]
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩
  dsimp only
  by_cases hcond : x1 + x2 = (l, 0) ∧ m1 + m2 = m ∧ ∀ j, Odd (theta j) → m j ≤ 1
  · rw [if_pos hcond]
    have hfst : x1.1 + x2.1 = l := congrArg Prod.fst hcond.1
    by_cases h1 : x1.2 ≠ 0
    · rw [hs x1 m1 (Or.inl h1)]
      simp
    · by_cases h2 : x2.2 ≠ 0
      · rw [ha x2 m2 (Or.inl h2)]
        simp
      · by_cases hc1 : x1.1 ∈ C
        · have hc2 : x2.1 ∉ C := by
            intro hc2
            apply hl
            have hmem : x1.1 + x2.1 ∈ C := add_mem hc1 hc2
            rwa [hfst] at hmem
          rw [ha x2 m2 (Or.inr hc2)]
          simp
        · rw [hs x1 m1 (Or.inr hc1)]
          simp
  · rw [if_neg hcond]

open scoped Classical in
/-- Expansion of the chamber scalar action at a chamber target: a leading term
from the empty split of the input, plus a sum over the remaining finite splits. -/
theorem fourierChamberScalarBasis_action_expand
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {e : L →+ ℝ} {theta : J → ℤ}
    {s : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a v : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (hs : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → s x m = 0)
    (ha : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → a x m = 0)
    (hact : FourierChamberScalarAction theta s a v) (l : L) (m : J →₀ ℕ) :
    v (l, 0) m =
      (if ∀ j, Odd (theta j) → m j ≤ 1 then
        (s (l, 0) m).map (algebraMap ℂ H) * a (0, 0) 0 else 0) +
      ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
        (if ∀ j, Odd (theta j) → m j ≤ 1 then
          bulkKoszulSign theta
              (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((s (p.1, 0) p.2.1).map (algebraMap ℂ H) * a (l - p.1, 0) p.2.2)
          else 0) := by
  classical
  by_cases hl : l ∈ C
  · have hlead_mem : (l, (m, 0)) ∈ fourierChamberScalarBasisParts C e hfin l m :=
      (fourierChamberScalarBasisParts_mem he hfin).mpr ⟨hl, by simp, by simp⟩
    have hinj : Function.Injective
        (fun p : L × ((J →₀ ℕ) × (J →₀ ℕ)) =>
          (((p.1, (0 : ℤ)), p.2.1), ((l - p.1, (0 : ℤ)), p.2.2))) := by
      intro p q h
      have h1 : p.1 = q.1 :=
        congrArg (fun t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) => t.1.1.1) h
      have h2 : p.2.1 = q.2.1 :=
        congrArg (fun t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) => t.1.2) h
      have h3 : p.2.2 = q.2.2 :=
        congrArg (fun t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) => t.2.2) h
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hsum : v (l, 0) m =
        ∑ p ∈ fourierChamberScalarBasisParts C e hfin l m,
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              ((s (p.1, 0) p.2.1).map (algebraMap ℂ H) * a (l - p.1, 0) p.2.2)
            else 0) := by
      have h2 := (hact (l, 0) m).2
      dsimp only at h2
      rw [h2]
      refine (finsum_eq_sum_of_support_subset
        (s := (fourierChamberScalarBasisParts C e hfin l m).map
          ⟨fun p : L × ((J →₀ ℕ) × (J →₀ ℕ)) =>
            (((p.1, (0 : ℤ)), p.2.1), ((l - p.1, (0 : ℤ)), p.2.2)), hinj⟩) _ ?_).trans ?_
      · rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩ ht
        rw [Function.mem_support] at ht
        dsimp only at ht
        rw [Finset.mem_coe, Finset.mem_map]
        by_cases hcond : x1 + x2 = (l, 0) ∧ m1 + m2 = m ∧
            ∀ j, Odd (theta j) → m j ≤ 1
        · rw [if_pos hcond] at ht
          by_cases h1 : x1.2 ≠ 0
          · exfalso
            apply ht
            rw [hs x1 m1 (Or.inl h1)]
            simp
          · by_cases hc1 : x1.1 ∈ C
            · by_cases h2 : x2.2 ≠ 0
              · exfalso
                apply ht
                rw [ha x2 m2 (Or.inl h2)]
                simp
              · by_cases hc2 : x2.1 ∈ C
                · refine ⟨(x1.1, (m1, m2)), ?_, ?_⟩
                  · rw [fourierChamberScalarBasisParts_mem he hfin]
                    refine ⟨hc1, ?_, hcond.2.1⟩
                    have hfst : x1.1 + x2.1 = l := congrArg Prod.fst hcond.1
                    have hll : l - x1.1 = x2.1 := by rw [← hfst]; abel
                    rw [hll]
                    exact hc2
                  · have hfst : x1.1 + x2.1 = l := congrArg Prod.fst hcond.1
                    have hll : l - x1.1 = x2.1 := by rw [← hfst]; abel
                    exact Prod.ext (Prod.ext (Prod.ext rfl (not_not.mp h1).symm) rfl)
                      (Prod.ext (Prod.ext hll (not_not.mp h2).symm) rfl)
                · exfalso
                  apply ht
                  rw [ha x2 m2 (Or.inr hc2)]
                  simp
            · exfalso
              apply ht
              rw [hs x1 m1 (Or.inr hc1)]
              simp
        · exfalso
          rw [if_neg hcond] at ht
          exact ht rfl
      · rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro p hp
        have hpmem := (fourierChamberScalarBasisParts_mem he hfin).mp hp
        by_cases hodd : ∀ j, Odd (theta j) → m j ≤ 1
        · rw [if_pos hodd,
            if_pos ⟨Prod.ext (by show p.1 + (l - p.1) = l; abel) (by simp), hpmem.2.2, hodd⟩]
          rfl
        · rw [if_neg hodd, if_neg (fun hc => hodd hc.2.2)]
    rw [hsum, ← Finset.add_sum_erase _ _ hlead_mem]
    congr 1
    by_cases hodd : ∀ j, Odd (theta j) → m j ≤ 1
    · rw [if_pos hodd, if_pos hodd,
        fourierChamberScalarBasis_bulkKoszulSign_sorted, one_smul, sub_self]
    · rw [if_neg hodd, if_neg hodd]
  · rw [fourierChamberScalarBasis_action_apply_eq_zero_of_not_mem hs ha hact hl]
    have hlead0 : (if ∀ j, Odd (theta j) → m j ≤ 1 then
        (s (l, 0) m).map (algebraMap ℂ H) * a (0, 0) 0 else 0) = 0 := by
      by_cases hodd : ∀ j, Odd (theta j) → m j ≤ 1 <;>
        simp [hodd, hs (l, 0) m (Or.inr hl)]
    rw [hlead0, zero_add]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    exfalso
    have hmem := (fourierChamberScalarBasisParts_mem he hfin).mp
      (Finset.mem_of_mem_erase hp)
    apply hl
    have hmemC : p.1 + (l - p.1) ∈ C := add_mem hmem.1 hmem.2.1
    have hll : p.1 + (l - p.1) = l := by abel
    rwa [hll] at hmemC

open scoped Classical in
/-- For a chamber-supported scalar and chamber-supported input, some output
realizes the chamber scalar action, given by the finite split sum at chamber
targets and zero elsewhere. -/
theorem fourierChamberScalarBasis_action_exists
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {e : L →+ ℝ} {theta : J → ℤ}
    {s : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (hs : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → s x m = 0)
    (ha : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → a x m = 0) :
    ∃ v : (L × ℤ) → (J →₀ ℕ) → Polynomial H,
      FourierChamberScalarAction theta s a v ∧
      (∀ l k m, k ≠ 0 → v (l, k) m = 0) ∧
      ∀ l m, v (l, 0) m =
        ∑ p ∈ fourierChamberScalarBasisParts C e hfin l m,
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              ((s (p.1, 0) p.2.1).map (algebraMap ℂ H) * a (l - p.1, 0) p.2.2)
            else 0) := by
  classical
  refine ⟨fun x m => if h : x.2 = 0 then
    ∑ p ∈ fourierChamberScalarBasisParts C e hfin x.1 m,
      (if ∀ j, Odd (theta j) → m j ≤ 1 then
        bulkKoszulSign theta
            (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((s (p.1, 0) p.2.1).map (algebraMap ℂ H) * a (x.1 - p.1, 0) p.2.2)
        else 0) else 0, ?_, ?_, ?_⟩
  · intro x m term
    by_cases hx : x.2 = 0
    · obtain ⟨l, rfl⟩ : ∃ l, x = (l, 0) := ⟨x.1, Prod.ext rfl hx⟩
      have hinj : Function.Injective
          (fun p : L × ((J →₀ ℕ) × (J →₀ ℕ)) =>
            (((p.1, (0 : ℤ)), p.2.1), ((l - p.1, (0 : ℤ)), p.2.2))) := by
        intro p q h
        have h1 : p.1 = q.1 :=
          congrArg (fun t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) => t.1.1.1) h
        have h2 : p.2.1 = q.2.1 :=
          congrArg (fun t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) => t.1.2) h
        have h3 : p.2.2 = q.2.2 :=
          congrArg (fun t : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) => t.2.2) h
        exact Prod.ext h1 (Prod.ext h2 h3)
      have hzero : ∀ t, t ∉ (fourierChamberScalarBasisParts C e hfin l m).map
          ⟨fun p : L × ((J →₀ ℕ) × (J →₀ ℕ)) =>
            (((p.1, (0 : ℤ)), p.2.1), ((l - p.1, (0 : ℤ)), p.2.2)), hinj⟩ → term t = 0 := by
        rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩ ht
        by_cases hcond : x1 + x2 = (l, 0) ∧ m1 + m2 = m ∧
            ∀ j, Odd (theta j) → m j ≤ 1
        · by_cases h1 : x1.2 ≠ 0
          · simp only [term, if_pos hcond, hs x1 m1 (Or.inl h1),
              Polynomial.map_zero, zero_mul, smul_zero]
          · by_cases hc1 : x1.1 ∈ C
            · by_cases h2 : x2.2 ≠ 0
              · simp only [term, if_pos hcond, ha x2 m2 (Or.inl h2), mul_zero,
                  smul_zero]
              · by_cases hc2 : x2.1 ∈ C
                · exfalso
                  apply ht
                  rw [Finset.mem_map]
                  refine ⟨(x1.1, (m1, m2)), ?_, ?_⟩
                  · rw [fourierChamberScalarBasisParts_mem he hfin]
                    refine ⟨hc1, ?_, hcond.2.1⟩
                    have hfst : x1.1 + x2.1 = l := congrArg Prod.fst hcond.1
                    have hll : l - x1.1 = x2.1 := by rw [← hfst]; abel
                    rw [hll]
                    exact hc2
                  · have hfst : x1.1 + x2.1 = l := congrArg Prod.fst hcond.1
                    have hll : l - x1.1 = x2.1 := by rw [← hfst]; abel
                    exact Prod.ext (Prod.ext (Prod.ext rfl (not_not.mp h1).symm) rfl)
                      (Prod.ext (Prod.ext hll (not_not.mp h2).symm) rfl)
                · simp only [term, if_pos hcond, ha x2 m2 (Or.inr hc2), mul_zero,
                    smul_zero]
            · simp only [term, if_pos hcond, hs x1 m1 (Or.inr hc1),
                Polynomial.map_zero, zero_mul, smul_zero]
        · simp only [term, if_neg hcond]
      refine ⟨?_, ?_⟩
      · refine Set.Finite.subset (Finset.finite_toSet
          ((fourierChamberScalarBasisParts C e hfin l m).map
            ⟨fun p : L × ((J →₀ ℕ) × (J →₀ ℕ)) =>
              (((p.1, (0 : ℤ)), p.2.1), ((l - p.1, (0 : ℤ)), p.2.2)), hinj⟩)) ?_
        intro t ht
        rw [Function.mem_support] at ht
        by_contra htmap
        apply ht
        apply hzero
        simpa using htmap
      · have hsupp : Function.support term ⊆
            ↑((fourierChamberScalarBasisParts C e hfin l m).map
              ⟨fun p : L × ((J →₀ ℕ) × (J →₀ ℕ)) =>
                (((p.1, (0 : ℤ)), p.2.1), ((l - p.1, (0 : ℤ)), p.2.2)), hinj⟩) := by
          intro t ht
          rw [Function.mem_support] at ht
          by_contra htmap
          apply ht
          apply hzero
          simpa using htmap
        dsimp only
        rw [dif_pos rfl, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map]
        apply Finset.sum_congr rfl
        intro p hp
        have hpmem := (fourierChamberScalarBasisParts_mem he hfin).mp hp
        by_cases hodd : ∀ j, Odd (theta j) → m j ≤ 1
        · simp only [term, if_pos hodd]
          rw [if_pos ⟨Prod.ext (by show p.1 + (l - p.1) = l; abel) (by simp), hpmem.2.2, hodd⟩]
          rfl
        · simp only [term, if_neg hodd]
          rw [if_neg (fun hc => hodd hc.2.2)]
    · refine ⟨?_, ?_⟩
      · refine Set.Finite.subset Set.finite_empty ?_
        rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩ ht
        rw [Function.mem_support] at ht
        exfalso
        apply ht
        by_cases hcond : x1 + x2 = x ∧ m1 + m2 = m ∧ ∀ j, Odd (theta j) → m j ≤ 1
        · have hsnd : x1.2 + x2.2 = x.2 := congrArg Prod.snd hcond.1
          by_cases h1 : x1.2 ≠ 0
          · simp only [term, if_pos hcond, hs x1 m1 (Or.inl h1),
              Polynomial.map_zero, zero_mul, smul_zero]
          · have h2ne : x2.2 ≠ 0 := by
              intro h20
              apply hx
              rw [← hsnd, h20]
              simp [show x1.2 = 0 from not_not.mp h1]
            simp only [term, if_pos hcond, ha x2 m2 (Or.inl h2ne), mul_zero,
              smul_zero]
        · simp only [term, if_neg hcond]
      · dsimp only
        rw [dif_neg hx]
        symm
        apply finsum_eq_zero_of_forall_eq_zero
        rintro ⟨⟨x1, m1⟩, ⟨x2, m2⟩⟩
        by_cases hcond : x1 + x2 = x ∧ m1 + m2 = m ∧ ∀ j, Odd (theta j) → m j ≤ 1
        · have hsnd : x1.2 + x2.2 = x.2 := congrArg Prod.snd hcond.1
          by_cases h1 : x1.2 ≠ 0
          · simp only [term, if_pos hcond, hs x1 m1 (Or.inl h1),
              Polynomial.map_zero, zero_mul, smul_zero]
          · have h2ne : x2.2 ≠ 0 := by
              intro h20
              apply hx
              rw [← hsnd, h20]
              simp [show x1.2 = 0 from not_not.mp h1]
            simp only [term, if_pos hcond, ha x2 m2 (Or.inl h2ne), mul_zero,
              smul_zero]
        · simp only [term, if_neg hcond]
  · intro l k m hk
    dsimp only
    rw [dif_neg hk]
  · intro l m
    dsimp only
    rw [dif_pos rfl]

open scoped Classical in
/-- The defining property of the chamber scalar action at one target: only finitely many
pairs contribute, and the output is the sum of the signed terms over all pairs. -/
theorem fourierChamberScalarAction_spec {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ)
    (c : L → (J →₀ ℕ) → Polynomial ℂ) (v out : L → (J →₀ ℕ) → Polynomial H)
    (h : FourierChamberScalarAction bulk c v out) (l : L) (m : J →₀ ℕ) :
    (Function.support (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
      if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
        bulkKoszulSign bulk (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
          ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
      else 0)).Finite ∧
    out l m = ∑ᶠ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
        bulkKoszulSign bulk (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
          ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
      else 0) := by
  have h2 := h l m
  exact h2

open scoped Classical in
/-- To show the chamber scalar action holds for an output, it is enough to check at every
target finite support and the signed pair sum. -/
theorem fourierChamberScalarAction_of_spec {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ)
    (c : L → (J →₀ ℕ) → Polynomial ℂ) (v out : L → (J →₀ ℕ) → Polynomial H)
    (h : ∀ l m,
      (Function.support (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          bulkKoszulSign bulk (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
        else 0)).Finite ∧
      out l m = ∑ᶠ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          bulkKoszulSign bulk (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
        else 0)) :
    FourierChamberScalarAction bulk c v out := by
  intro l m term
  exact h l m

open scoped Classical in
/-- The chamber scalar action is subtractive in the scalar family and in the
value: the action of a difference of scalars is the difference of the values. -/
theorem fourierChamberScalarAction_sub_scalar {E J H : Type} [AddCommMonoid E]
    [LinearOrder J] [Ring H] [Algebra ℂ H] {theta : J → ℤ}
    {s s' : E → (J →₀ ℕ) → Polynomial ℂ}
    {a v v' : E → (J →₀ ℕ) → Polynomial H}
    (h : FourierChamberScalarAction theta s a v)
    (h' : FourierChamberScalarAction theta s' a v') :
    FourierChamberScalarAction theta (fun x m => s' x m - s x m) a
      (fun x m => v' x m - v x m) := by
  intro l m term
  have h1 := h l m
  have h2 := h' l m
  dsimp only at h1 h2
  obtain ⟨hfin1, hsum1⟩ := h1
  obtain ⟨hfin2, hsum2⟩ := h2
  have hfun : (fun t : (E × (J →₀ ℕ)) × (E × (J →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
          bulkKoszulSign theta
              (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((((fun x m => s' x m - s x m) t.1.1 t.1.2).map (algebraMap ℂ H)) *
              a t.2.1 t.2.2)
          else 0) =
      fun t => (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
          bulkKoszulSign theta
              (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((s' t.1.1 t.1.2).map (algebraMap ℂ H) * a t.2.1 t.2.2)
          else 0) -
        (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
          bulkKoszulSign theta
              (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((s t.1.1 t.1.2).map (algebraMap ℂ H) * a t.2.1 t.2.2)
          else 0) := by
    funext t
    dsimp only
    by_cases hcond : t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
        (∀ j, Odd (theta j) → m j ≤ 1)
    · simp [hcond, sub_mul, smul_sub]
      rw [if_pos hcond.2.2, if_pos hcond.2.2, if_pos hcond.2.2]
    · simp [hcond]
  refine ⟨?_, ?_⟩
  · simp only [term]
    rw [hfun]
    refine (hfin2.union hfin1).subset ?_
    intro t ht
    rw [Function.mem_support] at ht
    by_cases h2t : (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧
        (∀ j, Odd (theta j) → m j ≤ 1) then
          bulkKoszulSign theta
              (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((s' t.1.1 t.1.2).map (algebraMap ℂ H) * a t.2.1 t.2.2)
          else 0) = 0
    · refine Set.mem_union_right _ ?_
      rw [Function.mem_support]
      intro hf0
      exact ht (by rw [h2t, hf0, sub_self])
    · refine Set.mem_union_left _ ?_
      rw [Function.mem_support]
      exact h2t
  · simp only [term]
    rw [hfun, finsum_sub_distrib hfin2 hfin1, ← hsum2, ← hsum1]

open scoped Classical in
/-- `FourierChamberScalarAction` holds exactly when, at every lattice exponent and bulk
monomial, the convolution term family has finite support and sums to the output coefficient. -/
theorem fourierChamberScalarAction_iff {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c : L → (J →₀ ℕ) → Polynomial ℂ)
    (v out : L → (J →₀ ℕ) → Polynomial H) :
    FourierChamberScalarAction bulk c v out ↔ ∀ l m,
      (Function.support (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          let word := t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort
          bulkKoszulSign bulk word.get •
            ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
        else 0)).Finite ∧
      out l m = ∑ᶠ t, (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          let word := t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort
          bulkKoszulSign bulk word.get •
            ((c t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
        else 0) t := Iff.rfl

end HodgeAtoms
