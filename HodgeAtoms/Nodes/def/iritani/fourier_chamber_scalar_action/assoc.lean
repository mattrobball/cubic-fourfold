module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.sign
import Mathlib.Algebra.BigOperators.Finprod

public section

open scoped Classical

namespace HodgeAtoms

/-- Left triple term: the outer sign for `(cc, v)` times the mapped inner `(c, c')` term. -/
private noncomputable def assocLeftTerm {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c c' : L → (J →₀ ℕ) → Polynomial ℂ)
    (v : L → (J →₀ ℕ) → Polynomial H)
    (q p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) : Polynomial H :=
  bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
    (((if p.1.1 + p.2.1 = q.1.1 ∧ p.1.2 + p.2.2 = q.1.2 ∧
        (∀ j, Odd (bulk j) → q.1.2 j ≤ 1) then
      bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
        ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
    else 0).map (algebraMap ℂ H)) * v q.2.1 q.2.2)

/-- Right triple term: the outer sign for `(c, cv)` times `c` times the inner `(c', v)` term. -/
private noncomputable def assocRightTerm {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c c' : L → (J →₀ ℕ) → Polynomial ℂ)
    (v : L → (J →₀ ℕ) → Polynomial H)
    (q p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) : Polynomial H :=
  bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
    ((c q.1.1 q.1.2).map (algebraMap ℂ H) *
      (if p.1.1 + p.2.1 = q.2.1 ∧ p.1.2 + p.2.2 = q.2.2 ∧
          (∀ j, Odd (bulk j) → q.2.2 j ≤ 1) then
        bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c' p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
      else 0))

/-- Left expansion: the `ccv` value is the double sum over combined pairs and their splits. -/
private theorem assoc_left_expand {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c c' cc : L → (J →₀ ℕ) → Polynomial ℂ)
    (v ccv : L → (J →₀ ℕ) → Polynomial H)
    (hfin : ∀ (l : L) (m : J →₀ ℕ), {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0}.Finite)
    (hcc : FourierChamberScalarAction (H := ℂ) bulk c c' cc)
    (hccv : FourierChamberScalarAction bulk cc v ccv)
    (l : L) (m : J →₀ ℕ) (hodd : ∀ j, Odd (bulk j) → m j ≤ 1) :
    ccv l m = ∑ q ∈ ((hfin l m).toFinset.image (fun t => (t.1 + t.2.1, t.2.2))),
      ∑ p ∈ ((hfin l m).toFinset.image (fun t => (t.1, t.2.1))), assocLeftTerm bulk c c' v q p := by
  have hcc_exp : ∀ l' m', cc l' m' =
      ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if p.1.1 + p.2.1 = l' ∧ p.1.2 + p.2.2 = m' ∧ (∀ j, Odd (bulk j) → m' j ≤ 1) then
          bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
        else 0) :=
    fun l' m' => (fourierChamberScalarAction_spec bulk c c' cc hcc l' m').2
  have hccv_exp : ∀ l' m', ccv l' m' =
      ∑ᶠ q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if q.1.1 + q.2.1 = l' ∧ q.1.2 + q.2.2 = m' ∧ (∀ j, Odd (bulk j) → m' j ≤ 1) then
          bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
            ((cc q.1.1 q.1.2).map (algebraMap ℂ H) * v q.2.1 q.2.2)
        else 0) :=
    fun l' m' => (fourierChamberScalarAction_spec bulk cc v ccv hccv l' m').2
  set T : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    (hfin l m).toFinset with hT
  have hTmem : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), t ∈ T ↔
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0 := by
    intro t
    rw [hT]
    exact Set.Finite.mem_toFinset _
  have hTsum : ∀ t ∈ T, t.1.1 + t.2.1.1 + t.2.2.1 = l ∧
      t.1.2 + t.2.1.2 + t.2.2.2 = m :=
    fun t ht => ⟨((hTmem t).mp ht).1, ((hTmem t).mp ht).2.1⟩
  have hTNZ : ∀ t ∈ T, c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧
      v t.2.2.1 t.2.2.2 ≠ 0 :=
    fun t ht => ⟨((hTmem t).mp ht).2.2.1, ((hTmem t).mp ht).2.2.2.1,
      ((hTmem t).mp ht).2.2.2.2⟩
  have hT_of : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      t.1.1 + t.2.1.1 + t.2.2.1 = l → t.1.2 + t.2.1.2 + t.2.2.2 = m →
      c t.1.1 t.1.2 ≠ 0 → c' t.2.1.1 t.2.1.2 ≠ 0 → v t.2.2.1 t.2.2.2 ≠ 0 → t ∈ T :=
    fun t h1 h2 h3 h4 h5 => (hTmem t).mpr ⟨h1, h2, h3, h4, h5⟩
  have hodd_le : ∀ {m' : J →₀ ℕ}, (∀ j, m' j ≤ m j) →
      ∀ j, Odd (bulk j) → m' j ≤ 1 :=
    fun hm' j hj => le_trans (hm' j) (hodd j hj)
  have hodd12T : ∀ t ∈ T, ∀ j, Odd (bulk j) → (t.1.2 + t.2.1.2) j ≤ 1 := by
    intro t ht j hj
    refine hodd_le (fun k => ?_) j hj
    have hle : (t.1.2 + t.2.1.2) k ≤ (t.1.2 + t.2.1.2 + t.2.2.2) k := by
      rw [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    rwa [(hTsum t ht).2] at hle
  have hodd23T : ∀ t ∈ T, ∀ j, Odd (bulk j) → (t.2.1.2 + t.2.2.2) j ≤ 1 := by
    intro t ht j hj
    refine hodd_le (fun k => ?_) j hj
    have hle : (t.2.1.2 + t.2.2.2) k ≤ (t.1.2 + t.2.1.2 + t.2.2.2) k := by
      have heq : (t.1.2 + t.2.1.2 + t.2.2.2) k =
          t.1.2 k + (t.2.1.2 + t.2.2.2) k := by
        simp only [Finsupp.add_apply, add_assoc]
      rw [heq]
      exact Nat.le_add_left _ _
    rwa [(hTsum t ht).2] at hle
  set QL : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1 + t.2.1, t.2.2)) with hQL
  set QR : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1, t.2.1 + t.2.2)) with hQR
  set P12 : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1, t.2.1)) with hP12
  set P23 : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.2.1, t.2.2)) with hP23
  have hQLsum : ∀ q ∈ QL, q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hTsum t ht
  have hQLodd : ∀ q ∈ QL, ∀ j, Odd (bulk j) → q.1.2 j ≤ 1 := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hodd12T t ht
  have hQLv : ∀ q ∈ QL, v q.2.1 q.2.2 ≠ 0 := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact (hTNZ t ht).2.2
  have hQRsum : ∀ q ∈ QR, q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := hTsum t ht
    constructor
    · show t.1.1 + (t.2.1.1 + t.2.2.1) = l
      rw [← add_assoc]
      exact h1
    · show t.1.2 + (t.2.1.2 + t.2.2.2) = m
      rw [← add_assoc]
      exact h2
  have hQRodd : ∀ q ∈ QR, ∀ j, Odd (bulk j) → q.2.2 j ≤ 1 := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hodd23T t ht
  have hQRc : ∀ q ∈ QR, c q.1.1 q.1.2 ≠ 0 := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact (hTNZ t ht).1
  have hP12NZ : ∀ p ∈ P12, c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0 := by
    rintro p hp
    rw [hP12, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(hTNZ t ht).1, (hTNZ t ht).2.1⟩
  have hP23NZ : ∀ p ∈ P23, c' p.1.1 p.1.2 ≠ 0 ∧ v p.2.1 p.2.2 ≠ 0 := by
    rintro p hp
    rw [hP23, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(hTNZ t ht).2.1, (hTNZ t ht).2.2⟩
  have hsuppL : Function.support
      (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          bulkKoszulSign bulk (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((cc t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
        else 0) ⊆ ↑QL := by
    intro q hq
    rw [Function.mem_support] at hq
    by_cases hcond : q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m ∧
        (∀ j, Odd (bulk j) → m j ≤ 1)
    · rw [if_pos hcond] at hq
      have hccne : cc q.1.1 q.1.2 ≠ 0 := by
        intro h0
        apply hq
        rw [h0]
        simp
      have hvne : v q.2.1 q.2.2 ≠ 0 := by
        intro h0
        apply hq
        rw [h0]
        simp
      have hex : ∃ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
          (if p.1.1 + p.2.1 = q.1.1 ∧ p.1.2 + p.2.2 = q.1.2 ∧
              (∀ j, Odd (bulk j) → q.1.2 j ≤ 1) then
            bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
          else 0) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hccne
        rw [hcc_exp q.1.1 q.1.2]
        exact finsum_eq_zero_of_forall_eq_zero hcon
      obtain ⟨p, hp⟩ := hex
      by_cases hcondp : p.1.1 + p.2.1 = q.1.1 ∧ p.1.2 + p.2.2 = q.1.2 ∧
          (∀ j, Odd (bulk j) → q.1.2 j ≤ 1)
      · rw [if_pos hcondp] at hp
        have hcne : c p.1.1 p.1.2 ≠ 0 := by
          intro h0
          apply hp
          rw [h0]
          simp
        have hc'ne : c' p.2.1 p.2.2 ≠ 0 := by
          intro h0
          apply hp
          rw [h0]
          simp
        have htT : (p.1, p.2, q.2) ∈ T := by
          apply hT_of
          · show p.1.1 + p.2.1 + q.2.1 = l
            rw [hcondp.1]
            exact hcond.1
          · show p.1.2 + p.2.2 + q.2.2 = m
            rw [hcondp.2.1]
            exact hcond.2.1
          · exact hcne
          · exact hc'ne
          · exact hvne
        rw [Finset.mem_coe, hQL, Finset.mem_image]
        exact ⟨(p.1, p.2, q.2), htT, Prod.ext (Prod.ext hcondp.1 hcondp.2.1) rfl⟩
      · rw [if_neg hcondp] at hp
        exact absurd rfl hp
    · rw [if_neg hcond] at hq
      exact absurd rfl hq
  have hsupp12 : ∀ q ∈ QL, Function.support
      (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if p.1.1 + p.2.1 = q.1.1 ∧ p.1.2 + p.2.2 = q.1.2 ∧
            (∀ j, Odd (bulk j) → q.1.2 j ≤ 1) then
          bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
        else 0) ⊆ ↑P12 := by
    intro q hq p hp
    rw [Function.mem_support] at hp
    by_cases hcond : p.1.1 + p.2.1 = q.1.1 ∧ p.1.2 + p.2.2 = q.1.2 ∧
        (∀ j, Odd (bulk j) → q.1.2 j ≤ 1)
    · rw [if_pos hcond] at hp
      have hcne : c p.1.1 p.1.2 ≠ 0 := by
        intro h0
        apply hp
        rw [h0]
        simp
      have hc'ne : c' p.2.1 p.2.2 ≠ 0 := by
        intro h0
        apply hp
        rw [h0]
        simp
      have htT : (p.1, p.2, q.2) ∈ T := by
        apply hT_of
        · show p.1.1 + p.2.1 + q.2.1 = l
          rw [hcond.1]
          exact (hQLsum q hq).1
        · show p.1.2 + p.2.2 + q.2.2 = m
          rw [hcond.2.1]
          exact (hQLsum q hq).2
        · exact hcne
        · exact hc'ne
        · exact hQLv q hq
      rw [Finset.mem_coe, hP12, Finset.mem_image]
      exact ⟨(p.1, p.2, q.2), htT, rfl⟩
    · rw [if_neg hcond] at hp
      exact absurd rfl hp
  have htermL : ∀ q ∈ QL,
      (if q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
        bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
          ((cc q.1.1 q.1.2).map (algebraMap ℂ H) * v q.2.1 q.2.2)
      else 0) =
      ∑ p ∈ P12, assocLeftTerm bulk c c' v q p := by
    intro q hq
    have hcond : q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m ∧
        (∀ j, Odd (bulk j) → m j ≤ 1) :=
      ⟨(hQLsum q hq).1, (hQLsum q hq).2, hodd⟩
    rw [if_pos hcond]
    have hccq : cc q.1.1 q.1.2 = ∑ p ∈ P12,
        (if p.1.1 + p.2.1 = q.1.1 ∧ p.1.2 + p.2.2 = q.1.2 ∧
            (∀ j, Odd (bulk j) → q.1.2 j ≤ 1) then
          bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
        else 0) := by
      rw [hcc_exp q.1.1 q.1.2]
      exact finsum_eq_sum_of_support_subset _ (hsupp12 q hq)
    rw [hccq, Polynomial.map_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rfl
  calc ccv l m
      = ∑ q ∈ QL, (if q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m ∧
          (∀ j, Odd (bulk j) → m j ≤ 1) then
          bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
            ((cc q.1.1 q.1.2).map (algebraMap ℂ H) * v q.2.1 q.2.2)
        else 0) := by
        rw [hccv_exp l m]
        exact finsum_eq_sum_of_support_subset _ hsuppL
    _ = ∑ q ∈ QL, ∑ p ∈ P12, assocLeftTerm bulk c c' v q p := by
        refine Finset.sum_congr rfl ?_
        intro q hq
        exact htermL q hq

/-- Finite support for the goal pair sum, from the triple finiteness. -/
private theorem assoc_goal_support_subset {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c c' : L → (J →₀ ℕ) → Polynomial ℂ)
    (v cv : L → (J →₀ ℕ) → Polynomial H)
    (hfin : ∀ (l : L) (m : J →₀ ℕ), {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0}.Finite)
    (hcv : FourierChamberScalarAction bulk c' v cv)
    (l : L) (m : J →₀ ℕ) (hodd : ∀ j, Odd (bulk j) → m j ≤ 1) :
    (Function.support
      (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          bulkKoszulSign bulk (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((c t.1.1 t.1.2).map (algebraMap ℂ H) * cv t.2.1 t.2.2)
        else 0)) ⊆
      ↑((hfin l m).toFinset.image (fun t => (t.1, t.2.1 + t.2.2))) := by
  have hcv_exp : ∀ l' m', cv l' m' =
      ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if p.1.1 + p.2.1 = l' ∧ p.1.2 + p.2.2 = m' ∧ (∀ j, Odd (bulk j) → m' j ≤ 1) then
          bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((c' p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
        else 0) :=
    fun l' m' => (fourierChamberScalarAction_spec bulk c' v cv hcv l' m').2
  set T : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    (hfin l m).toFinset with hT
  have hTmem : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), t ∈ T ↔
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0 := by
    intro t
    rw [hT]
    exact Set.Finite.mem_toFinset _
  have hTsum : ∀ t ∈ T, t.1.1 + t.2.1.1 + t.2.2.1 = l ∧
      t.1.2 + t.2.1.2 + t.2.2.2 = m :=
    fun t ht => ⟨((hTmem t).mp ht).1, ((hTmem t).mp ht).2.1⟩
  have hTNZ : ∀ t ∈ T, c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧
      v t.2.2.1 t.2.2.2 ≠ 0 :=
    fun t ht => ⟨((hTmem t).mp ht).2.2.1, ((hTmem t).mp ht).2.2.2.1,
      ((hTmem t).mp ht).2.2.2.2⟩
  have hT_of : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      t.1.1 + t.2.1.1 + t.2.2.1 = l → t.1.2 + t.2.1.2 + t.2.2.2 = m →
      c t.1.1 t.1.2 ≠ 0 → c' t.2.1.1 t.2.1.2 ≠ 0 → v t.2.2.1 t.2.2.2 ≠ 0 → t ∈ T :=
    fun t h1 h2 h3 h4 h5 => (hTmem t).mpr ⟨h1, h2, h3, h4, h5⟩
  have hodd_le : ∀ {m' : J →₀ ℕ}, (∀ j, m' j ≤ m j) →
      ∀ j, Odd (bulk j) → m' j ≤ 1 :=
    fun hm' j hj => le_trans (hm' j) (hodd j hj)
  have hodd12T : ∀ t ∈ T, ∀ j, Odd (bulk j) → (t.1.2 + t.2.1.2) j ≤ 1 := by
    intro t ht j hj
    refine hodd_le (fun k => ?_) j hj
    have hle : (t.1.2 + t.2.1.2) k ≤ (t.1.2 + t.2.1.2 + t.2.2.2) k := by
      rw [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    rwa [(hTsum t ht).2] at hle
  have hodd23T : ∀ t ∈ T, ∀ j, Odd (bulk j) → (t.2.1.2 + t.2.2.2) j ≤ 1 := by
    intro t ht j hj
    refine hodd_le (fun k => ?_) j hj
    have hle : (t.2.1.2 + t.2.2.2) k ≤ (t.1.2 + t.2.1.2 + t.2.2.2) k := by
      have heq : (t.1.2 + t.2.1.2 + t.2.2.2) k =
          t.1.2 k + (t.2.1.2 + t.2.2.2) k := by
        simp only [Finsupp.add_apply, add_assoc]
      rw [heq]
      exact Nat.le_add_left _ _
    rwa [(hTsum t ht).2] at hle
  set QL : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1 + t.2.1, t.2.2)) with hQL
  set QR : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1, t.2.1 + t.2.2)) with hQR
  set P12 : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1, t.2.1)) with hP12
  set P23 : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.2.1, t.2.2)) with hP23
  have hQLsum : ∀ q ∈ QL, q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hTsum t ht
  have hQLodd : ∀ q ∈ QL, ∀ j, Odd (bulk j) → q.1.2 j ≤ 1 := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hodd12T t ht
  have hQLv : ∀ q ∈ QL, v q.2.1 q.2.2 ≠ 0 := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact (hTNZ t ht).2.2
  have hQRsum : ∀ q ∈ QR, q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := hTsum t ht
    constructor
    · show t.1.1 + (t.2.1.1 + t.2.2.1) = l
      rw [← add_assoc]
      exact h1
    · show t.1.2 + (t.2.1.2 + t.2.2.2) = m
      rw [← add_assoc]
      exact h2
  have hQRodd : ∀ q ∈ QR, ∀ j, Odd (bulk j) → q.2.2 j ≤ 1 := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hodd23T t ht
  have hQRc : ∀ q ∈ QR, c q.1.1 q.1.2 ≠ 0 := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact (hTNZ t ht).1
  have hP12NZ : ∀ p ∈ P12, c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0 := by
    rintro p hp
    rw [hP12, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(hTNZ t ht).1, (hTNZ t ht).2.1⟩
  have hP23NZ : ∀ p ∈ P23, c' p.1.1 p.1.2 ≠ 0 ∧ v p.2.1 p.2.2 ≠ 0 := by
    rintro p hp
    rw [hP23, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(hTNZ t ht).2.1, (hTNZ t ht).2.2⟩
  have hsuppR : Function.support
      (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          bulkKoszulSign bulk (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((c t.1.1 t.1.2).map (algebraMap ℂ H) * cv t.2.1 t.2.2)
        else 0) ⊆ ↑QR := by
    intro q hq
    rw [Function.mem_support] at hq
    by_cases hcond : q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m ∧
        (∀ j, Odd (bulk j) → m j ≤ 1)
    · rw [if_pos hcond] at hq
      have hcne : c q.1.1 q.1.2 ≠ 0 := by
        intro h0
        apply hq
        rw [h0]
        simp
      have hcvne : cv q.2.1 q.2.2 ≠ 0 := by
        intro h0
        apply hq
        rw [h0]
        simp
      have hex : ∃ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
          (if p.1.1 + p.2.1 = q.2.1 ∧ p.1.2 + p.2.2 = q.2.2 ∧
              (∀ j, Odd (bulk j) → q.2.2 j ≤ 1) then
            bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              ((c' p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
          else 0) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply hcvne
        rw [hcv_exp q.2.1 q.2.2]
        exact finsum_eq_zero_of_forall_eq_zero hcon
      obtain ⟨p, hp⟩ := hex
      by_cases hcondp : p.1.1 + p.2.1 = q.2.1 ∧ p.1.2 + p.2.2 = q.2.2 ∧
          (∀ j, Odd (bulk j) → q.2.2 j ≤ 1)
      · rw [if_pos hcondp] at hp
        have hc'ne : c' p.1.1 p.1.2 ≠ 0 := by
          intro h0
          apply hp
          rw [h0]
          simp
        have hvne : v p.2.1 p.2.2 ≠ 0 := by
          intro h0
          apply hp
          rw [h0]
          simp
        have htT : (q.1, p.1, p.2) ∈ T := by
          apply hT_of
          · show q.1.1 + p.1.1 + p.2.1 = l
            rw [add_assoc, hcondp.1]
            exact hcond.1
          · show q.1.2 + p.1.2 + p.2.2 = m
            rw [add_assoc, hcondp.2.1]
            exact hcond.2.1
          · exact hcne
          · exact hc'ne
          · exact hvne
        rw [Finset.mem_coe, hQR, Finset.mem_image]
        exact ⟨(q.1, p.1, p.2), htT, Prod.ext rfl (Prod.ext hcondp.1 hcondp.2.1)⟩
      · rw [if_neg hcondp] at hp
        exact absurd rfl hp
    · rw [if_neg hcond] at hq
      exact absurd rfl hq
  exact hsuppR

/-- Right expansion: the goal sum as a double sum over combined pairs and splits. -/
private theorem assoc_right_expand {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c c' : L → (J →₀ ℕ) → Polynomial ℂ)
    (v cv : L → (J →₀ ℕ) → Polynomial H)
    (hfin : ∀ (l : L) (m : J →₀ ℕ), {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0}.Finite)
    (hcv : FourierChamberScalarAction bulk c' v cv)
    (l : L) (m : J →₀ ℕ) (hodd : ∀ j, Odd (bulk j) → m j ≤ 1) :
    (∑ q ∈ ((hfin l m).toFinset.image (fun t => (t.1, t.2.1 + t.2.2))),
      (if q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
        bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
          ((c q.1.1 q.1.2).map (algebraMap ℂ H) * cv q.2.1 q.2.2)
      else 0)) =
    ∑ q ∈ ((hfin l m).toFinset.image (fun t => (t.1, t.2.1 + t.2.2))), ∑ p ∈ ((hfin l m).toFinset.image (fun t => (t.2.1, t.2.2))), assocRightTerm bulk c c' v q p := by
  have hcv_exp : ∀ l' m', cv l' m' =
      ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if p.1.1 + p.2.1 = l' ∧ p.1.2 + p.2.2 = m' ∧ (∀ j, Odd (bulk j) → m' j ≤ 1) then
          bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((c' p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
        else 0) :=
    fun l' m' => (fourierChamberScalarAction_spec bulk c' v cv hcv l' m').2
  set T : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    (hfin l m).toFinset with hT
  have hTmem : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), t ∈ T ↔
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0 := by
    intro t
    rw [hT]
    exact Set.Finite.mem_toFinset _
  have hTsum : ∀ t ∈ T, t.1.1 + t.2.1.1 + t.2.2.1 = l ∧
      t.1.2 + t.2.1.2 + t.2.2.2 = m :=
    fun t ht => ⟨((hTmem t).mp ht).1, ((hTmem t).mp ht).2.1⟩
  have hTNZ : ∀ t ∈ T, c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧
      v t.2.2.1 t.2.2.2 ≠ 0 :=
    fun t ht => ⟨((hTmem t).mp ht).2.2.1, ((hTmem t).mp ht).2.2.2.1,
      ((hTmem t).mp ht).2.2.2.2⟩
  have hT_of : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      t.1.1 + t.2.1.1 + t.2.2.1 = l → t.1.2 + t.2.1.2 + t.2.2.2 = m →
      c t.1.1 t.1.2 ≠ 0 → c' t.2.1.1 t.2.1.2 ≠ 0 → v t.2.2.1 t.2.2.2 ≠ 0 → t ∈ T :=
    fun t h1 h2 h3 h4 h5 => (hTmem t).mpr ⟨h1, h2, h3, h4, h5⟩
  have hodd_le : ∀ {m' : J →₀ ℕ}, (∀ j, m' j ≤ m j) →
      ∀ j, Odd (bulk j) → m' j ≤ 1 :=
    fun hm' j hj => le_trans (hm' j) (hodd j hj)
  have hodd12T : ∀ t ∈ T, ∀ j, Odd (bulk j) → (t.1.2 + t.2.1.2) j ≤ 1 := by
    intro t ht j hj
    refine hodd_le (fun k => ?_) j hj
    have hle : (t.1.2 + t.2.1.2) k ≤ (t.1.2 + t.2.1.2 + t.2.2.2) k := by
      rw [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    rwa [(hTsum t ht).2] at hle
  have hodd23T : ∀ t ∈ T, ∀ j, Odd (bulk j) → (t.2.1.2 + t.2.2.2) j ≤ 1 := by
    intro t ht j hj
    refine hodd_le (fun k => ?_) j hj
    have hle : (t.2.1.2 + t.2.2.2) k ≤ (t.1.2 + t.2.1.2 + t.2.2.2) k := by
      have heq : (t.1.2 + t.2.1.2 + t.2.2.2) k =
          t.1.2 k + (t.2.1.2 + t.2.2.2) k := by
        simp only [Finsupp.add_apply, add_assoc]
      rw [heq]
      exact Nat.le_add_left _ _
    rwa [(hTsum t ht).2] at hle
  set QL : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1 + t.2.1, t.2.2)) with hQL
  set QR : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1, t.2.1 + t.2.2)) with hQR
  set P12 : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1, t.2.1)) with hP12
  set P23 : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.2.1, t.2.2)) with hP23
  have hQLsum : ∀ q ∈ QL, q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hTsum t ht
  have hQLodd : ∀ q ∈ QL, ∀ j, Odd (bulk j) → q.1.2 j ≤ 1 := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hodd12T t ht
  have hQLv : ∀ q ∈ QL, v q.2.1 q.2.2 ≠ 0 := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact (hTNZ t ht).2.2
  have hQRsum : ∀ q ∈ QR, q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := hTsum t ht
    constructor
    · show t.1.1 + (t.2.1.1 + t.2.2.1) = l
      rw [← add_assoc]
      exact h1
    · show t.1.2 + (t.2.1.2 + t.2.2.2) = m
      rw [← add_assoc]
      exact h2
  have hQRodd : ∀ q ∈ QR, ∀ j, Odd (bulk j) → q.2.2 j ≤ 1 := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hodd23T t ht
  have hQRc : ∀ q ∈ QR, c q.1.1 q.1.2 ≠ 0 := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact (hTNZ t ht).1
  have hP12NZ : ∀ p ∈ P12, c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0 := by
    rintro p hp
    rw [hP12, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(hTNZ t ht).1, (hTNZ t ht).2.1⟩
  have hP23NZ : ∀ p ∈ P23, c' p.1.1 p.1.2 ≠ 0 ∧ v p.2.1 p.2.2 ≠ 0 := by
    rintro p hp
    rw [hP23, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(hTNZ t ht).2.1, (hTNZ t ht).2.2⟩
  have hsupp23 : ∀ q ∈ QR, Function.support
      (fun p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if p.1.1 + p.2.1 = q.2.1 ∧ p.1.2 + p.2.2 = q.2.2 ∧
            (∀ j, Odd (bulk j) → q.2.2 j ≤ 1) then
          bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((c' p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
        else 0) ⊆ ↑P23 := by
    intro q hq p hp
    rw [Function.mem_support] at hp
    by_cases hcond : p.1.1 + p.2.1 = q.2.1 ∧ p.1.2 + p.2.2 = q.2.2 ∧
        (∀ j, Odd (bulk j) → q.2.2 j ≤ 1)
    · rw [if_pos hcond] at hp
      have hc'ne : c' p.1.1 p.1.2 ≠ 0 := by
        intro h0
        apply hp
        rw [h0]
        simp
      have hvne : v p.2.1 p.2.2 ≠ 0 := by
        intro h0
        apply hp
        rw [h0]
        simp
      have htT : (q.1, p.1, p.2) ∈ T := by
        apply hT_of
        · show q.1.1 + p.1.1 + p.2.1 = l
          rw [add_assoc, hcond.1]
          exact (hQRsum q hq).1
        · show q.1.2 + p.1.2 + p.2.2 = m
          rw [add_assoc, hcond.2.1]
          exact (hQRsum q hq).2
        · exact hQRc q hq
        · exact hc'ne
        · exact hvne
      rw [Finset.mem_coe, hP23, Finset.mem_image]
      exact ⟨(q.1, p.1, p.2), htT, rfl⟩
    · rw [if_neg hcond] at hp
      exact absurd rfl hp
  have htermR : ∀ q ∈ QR,
      (if q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
        bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
          ((c q.1.1 q.1.2).map (algebraMap ℂ H) * cv q.2.1 q.2.2)
      else 0) =
      ∑ p ∈ P23, assocRightTerm bulk c c' v q p := by
    intro q hq
    have hcond : q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m ∧
        (∀ j, Odd (bulk j) → m j ≤ 1) :=
      ⟨(hQRsum q hq).1, (hQRsum q hq).2, hodd⟩
    rw [if_pos hcond]
    have hcvq : cv q.2.1 q.2.2 = ∑ p ∈ P23,
        (if p.1.1 + p.2.1 = q.2.1 ∧ p.1.2 + p.2.2 = q.2.2 ∧
            (∀ j, Odd (bulk j) → q.2.2 j ≤ 1) then
          bulkKoszulSign bulk (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((c' p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
        else 0) := by
      rw [hcv_exp q.2.1 q.2.2]
      exact finsum_eq_sum_of_support_subset _ (hsupp23 q hq)
    rw [hcvq, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rfl
  refine Finset.sum_congr rfl ?_
  intro q hq
  exact htermR q hq


/-- The left and right double sums over triples agree, by reindexing over triples. -/
private theorem assoc_double_bij {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c c' : L → (J →₀ ℕ) → Polynomial ℂ)
    (v : L → (J →₀ ℕ) → Polynomial H)
    (hfin : ∀ (l : L) (m : J →₀ ℕ), {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0}.Finite)
    (l : L) (m : J →₀ ℕ) (hodd : ∀ j, Odd (bulk j) → m j ≤ 1) :
    (∑ q ∈ ((hfin l m).toFinset.image (fun t => (t.1 + t.2.1, t.2.2))), ∑ p ∈ ((hfin l m).toFinset.image (fun t => (t.1, t.2.1))), assocLeftTerm bulk c c' v q p) =
    ∑ q ∈ ((hfin l m).toFinset.image (fun t => (t.1, t.2.1 + t.2.2))), ∑ p ∈ ((hfin l m).toFinset.image (fun t => (t.2.1, t.2.2))), assocRightTerm bulk c c' v q p := by
  have hmapcomp : ∀ p : Polynomial ℂ,
      (p.map (algebraMap ℂ ℂ)).map (algebraMap ℂ H) = p.map (algebraMap ℂ H) :=
    fun p => by simp
  have hmapsmul : ∀ (a : ℤ) (p : Polynomial ℂ),
      (a • p).map (algebraMap ℂ H) = a • p.map (algebraMap ℂ H) :=
    fun a p => by simp
  set T : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    (hfin l m).toFinset with hT
  have hTmem : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), t ∈ T ↔
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0 := by
    intro t
    rw [hT]
    exact Set.Finite.mem_toFinset _
  have hTsum : ∀ t ∈ T, t.1.1 + t.2.1.1 + t.2.2.1 = l ∧
      t.1.2 + t.2.1.2 + t.2.2.2 = m :=
    fun t ht => ⟨((hTmem t).mp ht).1, ((hTmem t).mp ht).2.1⟩
  have hTNZ : ∀ t ∈ T, c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧
      v t.2.2.1 t.2.2.2 ≠ 0 :=
    fun t ht => ⟨((hTmem t).mp ht).2.2.1, ((hTmem t).mp ht).2.2.2.1,
      ((hTmem t).mp ht).2.2.2.2⟩
  have hT_of : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      t.1.1 + t.2.1.1 + t.2.2.1 = l → t.1.2 + t.2.1.2 + t.2.2.2 = m →
      c t.1.1 t.1.2 ≠ 0 → c' t.2.1.1 t.2.1.2 ≠ 0 → v t.2.2.1 t.2.2.2 ≠ 0 → t ∈ T :=
    fun t h1 h2 h3 h4 h5 => (hTmem t).mpr ⟨h1, h2, h3, h4, h5⟩
  have hodd_le : ∀ {m' : J →₀ ℕ}, (∀ j, m' j ≤ m j) →
      ∀ j, Odd (bulk j) → m' j ≤ 1 :=
    fun hm' j hj => le_trans (hm' j) (hodd j hj)
  have hodd12T : ∀ t ∈ T, ∀ j, Odd (bulk j) → (t.1.2 + t.2.1.2) j ≤ 1 := by
    intro t ht j hj
    refine hodd_le (fun k => ?_) j hj
    have hle : (t.1.2 + t.2.1.2) k ≤ (t.1.2 + t.2.1.2 + t.2.2.2) k := by
      rw [Finsupp.add_apply]
      exact Nat.le_add_right _ _
    rwa [(hTsum t ht).2] at hle
  have hodd23T : ∀ t ∈ T, ∀ j, Odd (bulk j) → (t.2.1.2 + t.2.2.2) j ≤ 1 := by
    intro t ht j hj
    refine hodd_le (fun k => ?_) j hj
    have hle : (t.2.1.2 + t.2.2.2) k ≤ (t.1.2 + t.2.1.2 + t.2.2.2) k := by
      have heq : (t.1.2 + t.2.1.2 + t.2.2.2) k =
          t.1.2 k + (t.2.1.2 + t.2.2.2) k := by
        simp only [Finsupp.add_apply, add_assoc]
      rw [heq]
      exact Nat.le_add_left _ _
    rwa [(hTsum t ht).2] at hle
  set QL : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1 + t.2.1, t.2.2)) with hQL
  set QR : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1, t.2.1 + t.2.2)) with hQR
  set P12 : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.1, t.2.1)) with hP12
  set P23 : Finset ((L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    T.image (fun t => (t.2.1, t.2.2)) with hP23
  have hQLsum : ∀ q ∈ QL, q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hTsum t ht
  have hQLodd : ∀ q ∈ QL, ∀ j, Odd (bulk j) → q.1.2 j ≤ 1 := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hodd12T t ht
  have hQLv : ∀ q ∈ QL, v q.2.1 q.2.2 ≠ 0 := by
    rintro q hq
    rw [hQL, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact (hTNZ t ht).2.2
  have hQRsum : ∀ q ∈ QR, q.1.1 + q.2.1 = l ∧ q.1.2 + q.2.2 = m := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := hTsum t ht
    constructor
    · show t.1.1 + (t.2.1.1 + t.2.2.1) = l
      rw [← add_assoc]
      exact h1
    · show t.1.2 + (t.2.1.2 + t.2.2.2) = m
      rw [← add_assoc]
      exact h2
  have hQRodd : ∀ q ∈ QR, ∀ j, Odd (bulk j) → q.2.2 j ≤ 1 := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hodd23T t ht
  have hQRc : ∀ q ∈ QR, c q.1.1 q.1.2 ≠ 0 := by
    rintro q hq
    rw [hQR, Finset.mem_image] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact (hTNZ t ht).1
  have hP12NZ : ∀ p ∈ P12, c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0 := by
    rintro p hp
    rw [hP12, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(hTNZ t ht).1, (hTNZ t ht).2.1⟩
  have hP23NZ : ∀ p ∈ P23, c' p.1.1 p.1.2 ≠ 0 ∧ v p.2.1 p.2.2 ≠ 0 := by
    rintro p hp
    rw [hP23, Finset.mem_image] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    exact ⟨(hTNZ t ht).2.1, (hTNZ t ht).2.2⟩
  set LS : Finset (Σ _ : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    QL.sigma (fun q => P12.filter (fun p => p.1 + p.2 = q.1)) with hLS
  set RS : Finset (Σ _ : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) :=
    QR.sigma (fun q => P23.filter (fun p => p.1 + p.2 = q.2)) with hRS
  have hvanishL : ∀ q ∈ QL, ∀ p ∈ P12, ¬ (p.1 + p.2 = q.1) →
      assocLeftTerm bulk c c' v q p = 0 := by
    intro q hq p hp hne
    have hcond : ¬ (p.1.1 + p.2.1 = q.1.1 ∧ p.1.2 + p.2.2 = q.1.2 ∧
        (∀ j, Odd (bulk j) → q.1.2 j ≤ 1)) := by
      intro hc
      exact hne (Prod.ext hc.1 hc.2.1)
    unfold assocLeftTerm
    rw [if_neg hcond]
    simp
  have hdoubleL : (∑ q ∈ QL, ∑ p ∈ P12, assocLeftTerm bulk c c' v q p) =
      ∑ x ∈ LS, assocLeftTerm bulk c c' v x.1 x.2 := by
    calc (∑ q ∈ QL, ∑ p ∈ P12, assocLeftTerm bulk c c' v q p)
        = ∑ q ∈ QL, ∑ p ∈ P12.filter (fun p => p.1 + p.2 = q.1),
            assocLeftTerm bulk c c' v q p := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
          intro p hp hnot
          exact hvanishL q hq p hp (fun hsum => hnot (Finset.mem_filter.mpr ⟨hp, hsum⟩))
      _ = ∑ x ∈ LS, assocLeftTerm bulk c c' v x.1 x.2 :=
          Finset.sum_sigma' QL _ _
  have hvanishR : ∀ q ∈ QR, ∀ p ∈ P23, ¬ (p.1 + p.2 = q.2) →
      assocRightTerm bulk c c' v q p = 0 := by
    intro q hq p hp hne
    have hcond : ¬ (p.1.1 + p.2.1 = q.2.1 ∧ p.1.2 + p.2.2 = q.2.2 ∧
        (∀ j, Odd (bulk j) → q.2.2 j ≤ 1)) := by
      intro hc
      exact hne (Prod.ext hc.1 hc.2.1)
    unfold assocRightTerm
    rw [if_neg hcond]
    simp
  have hdoubleR : (∑ y ∈ RS, assocRightTerm bulk c c' v y.1 y.2) =
      ∑ q ∈ QR, ∑ p ∈ P23, assocRightTerm bulk c c' v q p := by
    calc (∑ y ∈ RS, assocRightTerm bulk c c' v y.1 y.2)
        = ∑ q ∈ QR, ∑ p ∈ P23.filter (fun p => p.1 + p.2 = q.2),
            assocRightTerm bulk c c' v q p :=
          (Finset.sum_sigma' QR _ _).symm
      _ = ∑ q ∈ QR, ∑ p ∈ P23, assocRightTerm bulk c c' v q p := by
          refine Finset.sum_congr rfl ?_
          intro q hq
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro p hp hnot
          exact hvanishR q hq p hp (fun hsum => hnot (Finset.mem_filter.mpr ⟨hp, hsum⟩))
  have hbij : (∑ x ∈ LS, assocLeftTerm bulk c c' v x.1 x.2) =
      ∑ y ∈ RS, assocRightTerm bulk c c' v y.1 y.2 := by
    have hi : ∀ x ∈ LS, (⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩ :
        Σ _ : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ∈ RS := by
      rintro ⟨qL, pL⟩ hx
      rw [hLS, Finset.mem_sigma] at hx
      obtain ⟨hqL, hpL⟩ := hx
      rw [Finset.mem_filter] at hpL
      obtain ⟨hp12, hpsum⟩ := hpL
      have htT : (pL.1, pL.2, qL.2) ∈ T := by
        apply hT_of
        · show pL.1.1 + pL.2.1 + qL.2.1 = l
          have e1 : pL.1.1 + pL.2.1 = qL.1.1 := congrArg Prod.fst hpsum
          rw [e1]
          exact (hQLsum qL hqL).1
        · show pL.1.2 + pL.2.2 + qL.2.2 = m
          have e2 : pL.1.2 + pL.2.2 = qL.1.2 := congrArg Prod.snd hpsum
          rw [e2]
          exact (hQLsum qL hqL).2
        · exact (hP12NZ pL hp12).1
        · exact (hP12NZ pL hp12).2
        · exact hQLv qL hqL
      rw [hRS, Finset.mem_sigma]
      constructor
      · rw [hQR, Finset.mem_image]
        exact ⟨(pL.1, pL.2, qL.2), htT, rfl⟩
      · rw [Finset.mem_filter]
        constructor
        · rw [hP23, Finset.mem_image]
          exact ⟨(pL.1, pL.2, qL.2), htT, rfl⟩
        · rfl
    have hj : ∀ y ∈ RS, (⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩ :
        Σ _ : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)), (L × (J →₀ ℕ)) × (L × (J →₀ ℕ))) ∈ LS := by
      rintro ⟨qR, pR⟩ hy
      rw [hRS, Finset.mem_sigma] at hy
      obtain ⟨hqR, hpR⟩ := hy
      rw [Finset.mem_filter] at hpR
      obtain ⟨hp23, hpsum⟩ := hpR
      have htT : (qR.1, pR.1, pR.2) ∈ T := by
        apply hT_of
        · show qR.1.1 + pR.1.1 + pR.2.1 = l
          have e1 : pR.1.1 + pR.2.1 = qR.2.1 := congrArg Prod.fst hpsum
          rw [add_assoc, e1]
          exact (hQRsum qR hqR).1
        · show qR.1.2 + pR.1.2 + pR.2.2 = m
          have e2 : pR.1.2 + pR.2.2 = qR.2.2 := congrArg Prod.snd hpsum
          rw [add_assoc, e2]
          exact (hQRsum qR hqR).2
        · exact hQRc qR hqR
        · exact (hP23NZ pR hp23).1
        · exact (hP23NZ pR hp23).2
      rw [hLS, Finset.mem_sigma]
      constructor
      · rw [hQL, Finset.mem_image]
        exact ⟨(qR.1, pR.1, pR.2), htT, rfl⟩
      · rw [Finset.mem_filter]
        constructor
        · rw [hP12, Finset.mem_image]
          exact ⟨(qR.1, pR.1, pR.2), htT, rfl⟩
        · rfl
    refine Finset.sum_bij' (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun y _ => ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩) hi hj ?_ ?_ ?_
    · rintro ⟨qL, pL⟩ hx
      rw [hLS, Finset.mem_sigma] at hx
      obtain ⟨-, hpL⟩ := hx
      rw [Finset.mem_filter] at hpL
      obtain ⟨-, hpsum⟩ := hpL
      dsimp only
      exact Sigma.ext (Prod.ext hpsum rfl) (heq_of_eq rfl)
    · rintro ⟨qR, pR⟩ hy
      rw [hRS, Finset.mem_sigma] at hy
      obtain ⟨-, hpR⟩ := hy
      rw [Finset.mem_filter] at hpR
      obtain ⟨-, hpsum⟩ := hpR
      dsimp only
      exact Sigma.ext (Prod.ext rfl hpsum) (heq_of_eq rfl)
    · rintro ⟨qL, pL⟩ hx
      rw [hLS, Finset.mem_sigma] at hx
      obtain ⟨hqL, hpL⟩ := hx
      rw [Finset.mem_filter] at hpL
      obtain ⟨hp12, hpsum⟩ := hpL
      have htT : (pL.1, pL.2, qL.2) ∈ T := by
        apply hT_of
        · show pL.1.1 + pL.2.1 + qL.2.1 = l
          have e1 : pL.1.1 + pL.2.1 = qL.1.1 := congrArg Prod.fst hpsum
          rw [e1]
          exact (hQLsum qL hqL).1
        · show pL.1.2 + pL.2.2 + qL.2.2 = m
          have e2 : pL.1.2 + pL.2.2 = qL.1.2 := congrArg Prod.snd hpsum
          rw [e2]
          exact (hQLsum qL hqL).2
        · exact (hP12NZ pL hp12).1
        · exact (hP12NZ pL hp12).2
        · exact hQLv qL hqL
      have hcondL : pL.1.1 + pL.2.1 = qL.1.1 ∧ pL.1.2 + pL.2.2 = qL.1.2 ∧
          (∀ j, Odd (bulk j) → qL.1.2 j ≤ 1) :=
        ⟨congrArg Prod.fst hpsum, congrArg Prod.snd hpsum, hQLodd qL hqL⟩
      have hcondR : True ∧ True ∧
          (∀ j, Odd (bulk j) → (pL.2.2 + qL.2.2) j ≤ 1) :=
        ⟨trivial, trivial, hodd23T _ htT⟩
      have hodd_total : ∀ j, Odd (bulk j) → (pL.1.2 + pL.2.2 + qL.2.2) j ≤ 1 := by
        intro j hj
        have heq : pL.1.2 + pL.2.2 + qL.2.2 = m := by
          have e2 : pL.1.2 + pL.2.2 = qL.1.2 := congrArg Prod.snd hpsum
          rw [e2]
          exact (hQLsum qL hqL).2
        rw [heq]
        exact hodd j hj
      have hsign : bulkKoszulSign bulk (qL.1.2.toMultiset.sort ++ qL.2.2.toMultiset.sort).get *
            bulkKoszulSign bulk (pL.1.2.toMultiset.sort ++ pL.2.2.toMultiset.sort).get =
          bulkKoszulSign bulk (pL.1.2.toMultiset.sort ++
              (pL.2.2 + qL.2.2).toMultiset.sort).get *
            bulkKoszulSign bulk (pL.2.2.toMultiset.sort ++ qL.2.2.toMultiset.sort).get := by
        have h := bulkKoszulSign_sort_sort_mul_assoc bulk pL.1.2 pL.2.2 qL.2.2 hodd_total
        have e2 : pL.1.2 + pL.2.2 = qL.1.2 := congrArg Prod.snd hpsum
        rw [← e2]
        exact (mul_comm _ _).trans h
      unfold assocLeftTerm assocRightTerm
      dsimp only
      simp only [Prod.fst_add, Prod.snd_add]
      rw [if_pos hcondL, if_pos hcondR]
      simp only [hmapsmul, Polynomial.map_mul, hmapcomp]
      rw [smul_mul_assoc, smul_smul, mul_smul_comm, smul_smul, hsign,
        mul_assoc ((c pL.1.1 pL.1.2).map (algebraMap ℂ H))
          ((c' pL.2.1 pL.2.2).map (algebraMap ℂ H)) (v qL.2.1 qL.2.2)]
  exact hdoubleL.trans (hbij.trans hdoubleR)

/-- The signed convolution action of scalar families is associative: acting with `c` on the result
of acting with `c'` is acting with the convolution of `c` and `c'`. -/
@[blueprint "fourier_chamber_scalar_action_assoc"]
theorem fourierChamberScalarAction_assoc {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c c' cc : L → (J →₀ ℕ) → Polynomial ℂ)
    (v cv ccv : L → (J →₀ ℕ) → Polynomial H)
    (hfin : ∀ (l : L) (m : J →₀ ℕ), {t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) |
      t.1.1 + t.2.1.1 + t.2.2.1 = l ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      c t.1.1 t.1.2 ≠ 0 ∧ c' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0}.Finite)
    (hcc : FourierChamberScalarAction (H := ℂ) bulk c c' cc)
    (hcv : FourierChamberScalarAction bulk c' v cv)
    (hccv : FourierChamberScalarAction bulk cc v ccv) :
    FourierChamberScalarAction bulk c cv ccv := by
  refine fourierChamberScalarAction_of_spec bulk c cv ccv ?_
  intro l m
  have hccv_exp : ∀ l' m', ccv l' m' =
      ∑ᶠ q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if q.1.1 + q.2.1 = l' ∧ q.1.2 + q.2.2 = m' ∧ (∀ j, Odd (bulk j) → m' j ≤ 1) then
          bulkKoszulSign bulk (q.1.2.toMultiset.sort ++ q.2.2.toMultiset.sort).get •
            ((cc q.1.1 q.1.2).map (algebraMap ℂ H) * v q.2.1 q.2.2)
        else 0) :=
    fun l' m' => (fourierChamberScalarAction_spec bulk cc v ccv hccv l' m').2
  by_cases hodd : ∀ j, Odd (bulk j) → m j ≤ 1
  · refine ⟨((hfin l m).toFinset.image (fun t => (t.1, t.2.1 + t.2.2))).finite_toSet.subset
      (assoc_goal_support_subset bulk c c' v cv hfin hcv l m hodd), ?_⟩
    rw [assoc_left_expand bulk c c' cc v ccv hfin hcc hccv l m hodd,
      assoc_double_bij bulk c c' v hfin l m hodd,
      ← assoc_right_expand bulk c c' v cv hfin hcv l m hodd]
    exact (finsum_eq_sum_of_support_subset _
      (assoc_goal_support_subset bulk c c' v cv hfin hcv l m hodd)).symm
  · -- Case `m` repeats an odd variable: both sides are zero.
    have hnotodd : ¬ (∀ j, Odd (bulk j) → m j ≤ 1) := hodd
    have hzgoal : ∀ t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        (if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (bulk j) → m j ≤ 1) then
          bulkKoszulSign bulk (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((c t.1.1 t.1.2).map (algebraMap ℂ H) * cv t.2.1 t.2.2)
        else 0) = 0 :=
      fun t => if_neg (fun hc => hnotodd hc.2.2)
    refine ⟨?_, ?_⟩
    · exact Set.finite_empty.subset
        (fun t ht => absurd (hzgoal t) (Function.mem_support.mp ht))
    · have hzccv : ccv l m = 0 := by
        rw [hccv_exp l m]
        exact finsum_eq_zero_of_forall_eq_zero
          (fun t => if_neg (fun hc => hnotodd hc.2.2))
      rw [hzccv]
      exact (finsum_eq_zero_of_forall_eq_zero hzgoal).symm

end HodgeAtoms
