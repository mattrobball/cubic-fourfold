module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Coeff

public section

namespace HodgeAtoms

/-- The output of the chamber scalar action is unique. -/
theorem fourierChamberScalarAction_unique {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] {theta : J → ℤ} {c : L → (J →₀ ℕ) → Polynomial ℂ}
    {v out₁ out₂ : L → (J →₀ ℕ) → Polynomial H}
    (h₁ : FourierChamberScalarAction theta c v out₁)
    (h₂ : FourierChamberScalarAction theta c v out₂) : out₁ = out₂ := by
  funext l m
  rw [(fourierChamberScalarAction_spec theta c v out₁ h₁ l m).2,
    (fourierChamberScalarAction_spec theta c v out₂ h₂ l m).2]

/-- The zero input has zero action output. -/
theorem fourierChamberScalarAction_zero {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] {theta : J → ℤ} {c : L → (J →₀ ℕ) → Polynomial ℂ} :
    FourierChamberScalarAction (H := H) theta c 0 0 := by
  classical
  refine fourierChamberScalarAction_of_spec theta c 0 0 ?_
  intro l m
  have hz : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ H) * (0 : L → (J →₀ ℕ) → Polynomial H) p.2.1 p.2.2)
      else 0) = 0 := by
    intro p
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · exact Set.finite_empty.subset
      (fun p hp => absurd (hz p) (Function.mem_support.mp hp))
  · rw [finsum_eq_zero_of_forall_eq_zero hz]
    rfl

/-- The chamber scalar action is additive in the scalar. -/
theorem fourierChamberScalarAction_add_scalar {L J H : Type} [AddCommMonoid L]
    [LinearOrder J] [Ring H] [Algebra ℂ H] {theta : J → ℤ}
    {c₁ c₂ : L → (J →₀ ℕ) → Polynomial ℂ} {v out₁ out₂ : L → (J →₀ ℕ) → Polynomial H}
    (h₁ : FourierChamberScalarAction theta c₁ v out₁)
    (h₂ : FourierChamberScalarAction theta c₂ v out₂) :
    FourierChamberScalarAction theta (c₁ + c₂) v (out₁ + out₂) := by
  classical
  refine fourierChamberScalarAction_of_spec theta (c₁ + c₂) v (out₁ + out₂) ?_
  intro l m
  have hs₁ := fourierChamberScalarAction_spec theta c₁ v out₁ h₁ l m
  have hs₂ := fourierChamberScalarAction_spec theta c₂ v out₂ h₂ l m
  have hterm : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          (((c₁ + c₂) p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
      else 0) =
      (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c₁ p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
      else 0) +
      (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c₂ p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
      else 0) := by
    intro p
    split_ifs with hcond
    · simp only [Pi.add_apply, Polynomial.map_add, add_mul, smul_add]
    · simp
  refine ⟨?_, ?_⟩
  · refine Set.Finite.subset (hs₁.1.union hs₂.1) ?_
    intro p hp
    rw [Function.mem_support, hterm] at hp
    by_cases h1 : (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧
        (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c₁ p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
      else 0) = 0
    · refine Set.mem_union_right _ ?_
      rw [Function.mem_support]
      intro h0
      apply hp
      rw [h1, h0, add_zero]
    · exact Set.mem_union_left _ (Function.mem_support.mpr h1)
  · simp only [Pi.add_apply]
    rw [hs₁.2, hs₂.2, ← finsum_add_distrib hs₁.1 hs₂.1]
    exact finsum_congr (fun p => (hterm p).symm)

/-- Negating the scalar negates the action output. -/
theorem fourierChamberScalarAction_neg_scalar {L J H : Type} [AddCommMonoid L]
    [LinearOrder J] [Ring H] [Algebra ℂ H] {theta : J → ℤ}
    {c : L → (J →₀ ℕ) → Polynomial ℂ} {v out : L → (J →₀ ℕ) → Polynomial H}
    (h : FourierChamberScalarAction theta c v out) :
    FourierChamberScalarAction theta (-c) v (-out) := by
  classical
  refine fourierChamberScalarAction_of_spec theta (-c) v (-out) ?_
  intro l m
  have hs := fourierChamberScalarAction_spec theta c v out h l m
  have hterm : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          (((-c) p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
      else 0) =
      -((if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
      else 0)) := by
    intro p
    split_ifs with hcond
    · simp only [Pi.neg_apply, Polynomial.map_neg, neg_mul, smul_neg]
    · simp
  refine ⟨?_, ?_⟩
  · refine Set.Finite.subset hs.1 ?_
    intro p hp
    rw [Function.mem_support, hterm] at hp
    rw [Function.mem_support]
    intro h0
    apply hp
    rw [h0, neg_zero]
  · simp only [Pi.neg_apply]
    rw [hs.2, ← finsum_neg_distrib]
    exact finsum_congr (fun p => (hterm p).symm)

/-- The chamber scalar action is additive in the input. -/
theorem fourierChamberScalarAction_add_input {L J H : Type} [AddCommMonoid L]
    [LinearOrder J] [Ring H] [Algebra ℂ H] {theta : J → ℤ}
    {c : L → (J →₀ ℕ) → Polynomial ℂ} {v₁ v₂ out₁ out₂ : L → (J →₀ ℕ) → Polynomial H}
    (h₁ : FourierChamberScalarAction theta c v₁ out₁)
    (h₂ : FourierChamberScalarAction theta c v₂ out₂) :
    FourierChamberScalarAction theta c (v₁ + v₂) (out₁ + out₂) := by
  classical
  refine fourierChamberScalarAction_of_spec theta c (v₁ + v₂) (out₁ + out₂) ?_
  intro l m
  have hs₁ := fourierChamberScalarAction_spec theta c v₁ out₁ h₁ l m
  have hs₂ := fourierChamberScalarAction_spec theta c v₂ out₂ h₂ l m
  have hterm : ∀ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
      (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ H) * (v₁ + v₂) p.2.1 p.2.2)
      else 0) =
      (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ H) * v₁ p.2.1 p.2.2)
      else 0) +
      (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ H) * v₂ p.2.1 p.2.2)
      else 0) := by
    intro p
    split_ifs with hcond
    · simp only [Pi.add_apply, mul_add, smul_add]
    · simp
  refine ⟨?_, ?_⟩
  · refine Set.Finite.subset (hs₁.1.union hs₂.1) ?_
    intro p hp
    rw [Function.mem_support, hterm] at hp
    by_cases h1 : (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧
        (∀ j, Odd (theta j) → m j ≤ 1) then
        bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          ((c p.1.1 p.1.2).map (algebraMap ℂ H) * v₁ p.2.1 p.2.2)
      else 0) = 0
    · refine Set.mem_union_right _ ?_
      rw [Function.mem_support]
      intro h0
      apply hp
      rw [h1, h0, add_zero]
    · exact Set.mem_union_left _ (Function.mem_support.mpr h1)
  · simp only [Pi.add_apply]
    rw [hs₁.2, hs₂.2, ← finsum_add_distrib hs₁.1 hs₂.1]
    exact finsum_congr (fun p => (hterm p).symm)

/-- The action of a fixed scalar on a finite sum of inputs is the sum of the outputs. -/
theorem fourierChamberScalarAction_sum_input {L J H ι : Type} [AddCommMonoid L]
    [LinearOrder J] [Ring H] [Algebra ℂ H] {theta : J → ℤ}
    {c : L → (J →₀ ℕ) → Polynomial ℂ} {v out : ι → L → (J →₀ ℕ) → Polynomial H}
    (s : Finset ι) (h : ∀ i ∈ s, FourierChamberScalarAction theta c (v i) (out i)) :
    FourierChamberScalarAction theta c (∑ i ∈ s, v i) (∑ i ∈ s, out i) := by
  classical
  revert h
  induction s using Finset.induction with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact fourierChamberScalarAction_zero
  | insert a s ha ih =>
    intro hh
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact fourierChamberScalarAction_add_input
      (hh _ (Finset.mem_insert_self _ _))
      (ih (fun i hi => hh i (Finset.mem_insert_of_mem hi)))

/-- The convolution of two homogeneous chamber scalars supported in a submonoid is
homogeneous of the sum of the weights. -/
theorem fourierChamberScalarAction_weight {L J : Type} [AddCommGroup L] [LinearOrder J]
    {C : AddSubmonoid L} {weight : L →+ ℤ} {theta : J → ℤ} {u u' : ℤ}
    {c c' cc : L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : FourierChamberScalarWeight (C : Set L) weight theta u c)
    (hc' : FourierChamberScalarWeight (C : Set L) weight theta u' c')
    (h : FourierChamberScalarAction (H := ℂ) theta c c' cc) :
    FourierChamberScalarWeight (C : Set L) weight theta (u + u') cc := by
  classical
  have hc_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u c).mp hc
  have hc'_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u' c').mp hc'
  refine (fourierChamberScalarWeight_iff (C : Set L) weight theta (u + u') cc).mpr ⟨?_, ?_⟩
  · intro l m hnot
    have hcc := fourierChamberScalarAction_spec theta c c' cc h l m
    rw [hcc.2]
    apply finsum_eq_zero_of_forall_eq_zero
    rintro ⟨⟨d₁, m₁⟩, ⟨d₂, m₂⟩⟩
    by_cases hcond : d₁ + d₂ = l ∧ m₁ + m₂ = m ∧ (∀ j, Odd (theta j) → m j ≤ 1)
    · rw [if_pos hcond]
      rcases hnot with hl | ⟨j, hjo, hjm⟩
      · by_cases hd₁ : d₁ ∈ C
        · have hd₂ : d₂ ∉ C := by
            intro hd₂
            have hmem : l ∈ C := by
              rw [← hcond.1]
              exact add_mem hd₁ hd₂
            exact hl hmem
          have hz : c' d₂ m₂ = 0 := hc'_iff.1 _ _ (Or.inl hd₂)
          simp [hz]
        · have hz : c d₁ m₁ = 0 := hc_iff.1 _ _ (Or.inl hd₁)
          simp [hz]
      · exfalso
        exact not_lt.mpr (hcond.2.2 j hjo) hjm
    · rw [if_neg hcond]
  · intro l m k hkne
    have hcc := fourierChamberScalarAction_spec theta c c' cc h l m
    rw [hcc.2] at hkne
    have hex : ∃ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
        ((if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
          bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
        else 0).coeff k) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hkne
      rw [finsum_eq_sum_of_support_subset _
        (s := hcc.1.toFinset) (fun p hp => by
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          exact hp)]
      rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero (fun p _ => hcon p)
    obtain ⟨⟨⟨d₁, m₁⟩, ⟨d₂, m₂⟩⟩, hpne⟩ := hex
    by_cases hcond : d₁ + d₂ = l ∧ m₁ + m₂ = m ∧ (∀ j, Odd (theta j) → m j ≤ 1)
    · rw [if_pos hcond] at hpne
      have hsmul : ∀ (s : ℤ) (t : Polynomial ℂ), (s • t).coeff k = s • t.coeff k :=
        fun s t => by simp
      rw [hsmul] at hpne
      have hprodne :
          (((c d₁ m₁).map (algebraMap ℂ ℂ) * c' d₂ m₂).coeff k) ≠ 0 :=
        fun h0 => hpne (by rw [h0, smul_zero])
      rw [Polynomial.coeff_mul] at hprodne
      obtain ⟨x, hxmem, hxne⟩ : ∃ x ∈ Finset.antidiagonal k,
          (((c d₁ m₁).map (algebraMap ℂ ℂ)).coeff x.1 * (c' d₂ m₂).coeff x.2) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hprodne (Finset.sum_eq_zero (fun x hx => hcon x hx))
      rw [Finset.mem_antidiagonal] at hxmem
      obtain ⟨hmapne, hc2ne⟩ := mul_ne_zero_iff.mp hxne
      have hc1ne : (c d₁ m₁).coeff x.1 ≠ 0 :=
        fun h0 => hmapne (by rw [Polynomial.coeff_map, h0, map_zero])
      have hEq₁ := hc_iff.2 d₁ m₁ x.1 hc1ne
      have hEq₂ := hc'_iff.2 d₂ m₂ x.2 hc2ne
      have hwl : weight l = weight d₁ + weight d₂ := by
        rw [← hcond.1, map_add]
      have hwm : m.sum (fun j e => (e : ℤ) * theta j) =
          m₁.sum (fun j e => (e : ℤ) * theta j) +
            m₂.sum (fun j e => (e : ℤ) * theta j) := by
        rw [← hcond.2.1]
        exact Finsupp.sum_add_index' (fun j => by simp) (fun j a b => by simp [add_mul])
      have hkcast : (k : ℤ) = (x.1 : ℤ) + (x.2 : ℤ) := by exact_mod_cast hxmem.symm
      rw [hwl, hwm, hkcast]
      linarith
    · rw [if_neg hcond] at hpne
      simp at hpne

end HodgeAtoms
