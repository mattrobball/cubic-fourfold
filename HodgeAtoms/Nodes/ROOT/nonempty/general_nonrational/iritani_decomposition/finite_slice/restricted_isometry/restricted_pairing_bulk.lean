module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion

public noncomputable section

open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "BulkIdx[" d "]" => (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- Support restriction for the bulk generators of the restricted pairing: if the columns
`v i` contain only bulk coordinates in the finite range of `τIndex` and their nonzero
coefficients have the parity of their coordinates, then a linear combination of the columns with
degree-compatible coefficients has no `z` and the parity of `d a`. -/
theorem iritaniFiniteSlice_restrictedPairing_bulkSupport
    {du : ℤ} {laur : LaurentGradedCompletionData ℂ 2 du}
    {D : Type} [AddCommMonoid D] {degD : D →+ ℤ} {wtD : D →+ ℝ}
    {dτ : Pos → ℕ}
    (dataτ : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      D _ degD wtD dτ)
    {K : Type} [Fintype K]
    (τIndex : K ↪ Pos) (columnDegree : K → ℕ)
    (hdτ : ∀ j, dτ (τIndex j) = columnDegree j)
    (d : Pos → ℕ) (coord : K → Pos → ℂ)
    (hdeg_coord : ∀ i a, coord i a ≠ 0 → d a = columnDegree i)
    (stride : ℤ)
    (W : K → D → (K →₀ ℕ) → ℤ → ℂ)
    (hparW : ∀ (i : K) (c : D) (n : K →₀ ℕ) (r : ℤ),
      (∀ j, Odd (columnDegree j) → n j ≤ 1) → W i c n r ≠ 0 →
      n.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) =
        (columnDegree i : ZMod 2)) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (v : K → {x : coneBulkCompletedAlgebra dataτ //
        x ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)})
      (hseries : ∀ (i : K) (c : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
        (∀ j, Odd (columnDegree j) → n j ≤ 1) →
        laur.presentation.coefficient z k
          (coneBulkCoefficient dataτ c
            ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j : Pos => Even (dτ j)),
              (Finsupp.mapDomain τIndex n).support.subtype (fun j : Pos => Odd (dτ j)))
            (v i).val)
          = if z = 0 ∧ stride ∣ k then W i c n (k / stride) else 0)
      (gen : Pos → coneBulkCompletedAlgebra dataτ)
      (hgen : ∀ a : Pos, gen a = ∑ i : K, coord i a • (v i).val),
      ∀ (a : Pos) (c : D) (mb : BulkIdx[dτ]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ c mb (gen a)) ≠ 0 →
          z = 0 ∧ (mb.2.card : ZMod 2) = (d a : ZMod 2) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  classical
  let coeffT (y : coneBulkCompletedAlgebra dataτ) (c : D)
      (mb : BulkIdx[dτ]) (z : ℕ) (k : ℤ) : ℂ :=
    laur.presentation.coefficient z k (coneBulkCoefficient dataτ c mb y)
  intro v hseries gen hgen a c mb z k hne
  have hsumcoeff : coeffT (gen a) c mb z k =
      ∑ i : K, coord i a * coeffT (v i).val c mb z k := by
    rw [hgen a]
    dsimp only [coeffT]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hex : ∃ i : K, coord i a ≠ 0 ∧ coeffT (v i).val c mb z k ≠ 0 := by
    by_contra hcon
    apply hne
    rw [show laur.presentation.coefficient z k (coneBulkCoefficient dataτ c mb (gen a)) =
      coeffT (gen a) c mb z k from rfl]
    rw [hsumcoeff]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hci : coord i a = 0
    · simp [hci]
    · have hvi : coeffT (v i).val c mb z k = 0 := by
        by_contra hvi
        exact hcon ⟨i, hci, hvi⟩
      simp [hvi]
  obtain ⟨i, hci, hvi⟩ := hex
  have hdeg_i : d a = columnDegree i := hdeg_coord i a hci
  have hno_even : ∀ a' ∈ mb.1.support,
      a'.val ∈ (Finset.univ.map τIndex : Finset Pos) := by
    intro a' ha'
    by_contra hout
    have hzero := (mem_finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
      (v i).val).1 (v i).2 c mb (Or.inl ⟨a', ha', hout⟩)
    have hz0 : coeffT (v i).val c mb z k = 0 := by
      dsimp only [coeffT]
      rw [hzero, map_zero]
    exact hvi hz0
  have hno_odd : ∀ a' ∈ mb.2,
      a'.val ∈ (Finset.univ.map τIndex : Finset Pos) := by
    intro a' ha'
    by_contra hout
    have hzero := (mem_finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)
      (v i).val).1 (v i).2 c mb (Or.inr ⟨a', ha', hout⟩)
    have hz0 : coeffT (v i).val c mb z k = 0 := by
      dsimp only [coeffT]
      rw [hzero, map_zero]
    exact hvi hz0
  let nKfun : K → ℕ := fun j =>
    if hE : Even (dτ (τIndex j)) then mb.1 ⟨τIndex j, hE⟩
    else if hO : Odd (dτ (τIndex j)) then
      if (⟨τIndex j, hO⟩ : {a : Pos // Odd (dτ a)}) ∈ mb.2 then 1 else 0
    else 0
  let nK : K →₀ ℕ := Finsupp.equivFunOnFinite.symm nKfun
  have hnK_apply : ∀ j : K, nK j = nKfun j := by
    intro j
    exact congrFun (Finsupp.coe_equivFunOnFinite_symm nKfun) j
  have hnK_odd : ∀ j : K, Odd (columnDegree j) → nK j ≤ 1 := by
    intro j hj
    have hj' : Odd (dτ (τIndex j)) := by rw [hdτ j]; exact hj
    have hnotE : ¬ Even (dτ (τIndex j)) := Nat.not_even_iff_odd.mpr hj'
    rw [hnK_apply j]
    dsimp only [nKfun]
    simp only [dif_neg hnotE, dif_pos hj']
    split_ifs <;> omega
  let n' : Pos →₀ ℕ := Finsupp.mapDomain τIndex nK
  have hn'_apply : ∀ j : K, n' (τIndex j) = nK j := by
    intro j
    dsimp only [n']
    exact Finsupp.mapDomain_apply_of_injective τIndex.injective nK j
  have hmb_even : mb.1 = n'.subtypeDomain (fun j : Pos => Even (dτ j)) := by
    ext aa
    obtain ⟨av, ha⟩ := aa
    rw [Finsupp.subtypeDomain_apply]
    by_cases hr : ∃ j : K, τIndex j = av
    · rcases hr with ⟨j, hj⟩
      subst av
      have hnk : nK j = mb.1 ⟨τIndex j, ha⟩ := by
        rw [hnK_apply j]
        dsimp only [nKfun]
        rw [dif_pos ha]
      rw [hn'_apply j, hnk]
    · have hR0 : n' av = 0 := by
        dsimp only [n']
        exact Finsupp.mapDomain_of_notMem_range nK av (by
          intro hmem
          rcases hmem with ⟨j, hj⟩
          exact hr ⟨j, hj⟩)
      have hL0 : mb.1 ⟨av, ha⟩ = 0 := by
        by_contra hne'
        have hmem_support : (⟨av, ha⟩ : {a : Pos // Even (dτ a)}) ∈ mb.1.support :=
          Finsupp.mem_support_iff.mpr hne'
        have hmem_range := hno_even _ hmem_support
        simp only [Finset.mem_map] at hmem_range
        rcases hmem_range with ⟨j, -, hj⟩
        exact hr ⟨j, hj⟩
      rw [hL0, hR0]
  have hmb_odd : mb.2 = n'.support.subtype (fun j : Pos => Odd (dτ j)) := by
    ext aa
    obtain ⟨av, ha⟩ := aa
    rw [Finset.mem_subtype, Finsupp.mem_support_iff]
    by_cases hr : ∃ j : K, τIndex j = av
    · rcases hr with ⟨j, hj⟩
      subst av
      have hnotE : ¬ Even (dτ (τIndex j)) := Nat.not_even_iff_odd.mpr ha
      have hnk : nK j =
          if (⟨τIndex j, ha⟩ : {a : Pos // Odd (dτ a)}) ∈ mb.2 then 1 else 0 := by
        rw [hnK_apply j]
        dsimp only [nKfun]
        rw [dif_neg hnotE, dif_pos ha]
      rw [hn'_apply j, hnk]
      by_cases hin : (⟨τIndex j, ha⟩ : {a : Pos // Odd (dτ a)}) ∈ mb.2
      · simp [hin]
      · simp [hin]
    · have hR : n' av = 0 := by
        dsimp only [n']
        exact Finsupp.mapDomain_of_notMem_range nK av (by
          intro hmem
          rcases hmem with ⟨j, hj⟩
          exact hr ⟨j, hj⟩)
      have hL : (⟨av, ha⟩ : {a : Pos // Odd (dτ a)}) ∉ mb.2 := by
        intro hmem
        have hrange := hno_odd _ hmem
        simp only [Finset.mem_map] at hrange
        rcases hrange with ⟨j, -, hj⟩
        exact hr ⟨j, hj⟩
      simp [hR, hL]
  have hmb_eq : mb = (n'.subtypeDomain (fun j : Pos => Even (dτ j)),
      n'.support.subtype (fun j : Pos => Odd (dτ j))) :=
    Prod.ext hmb_even hmb_odd
  have hser := hseries i c nK z k hnK_odd
  have hser' : coeffT (v i).val c
      (n'.subtypeDomain (fun j : Pos => Even (dτ j)),
       n'.support.subtype (fun j : Pos => Odd (dτ j))) z k =
      if z = 0 ∧ stride ∣ k then W i c nK (k / stride) else 0 := by
    simpa only [coeffT, n'] using hser
  have hvi' : coeffT (v i).val c
      (n'.subtypeDomain (fun j : Pos => Even (dτ j)),
       n'.support.subtype (fun j : Pos => Odd (dτ j))) z k ≠ 0 := by
    rw [← hmb_eq]
    exact hvi
  have hif : (if z = 0 ∧ stride ∣ k then
      W i c nK (k / stride) else 0) ≠ 0 := by
    rw [← hser']
    exact hvi'
  by_cases hcond : z = 0 ∧ stride ∣ k
  · refine ⟨hcond.1, ?_⟩
    have hcoeffV : W i c nK (k / stride) ≠ 0 := by
      simpa [hcond] using hif
    have hparV := hparW i c nK (k / stride) hnK_odd hcoeffV
    have hodd_cast : ∀ n : ℕ, Odd n → (n : ZMod 2) = 1 :=
      fun n hn => (ZMod.natCast_eq_one_iff_odd).mpr hn
    have heven_cast : ∀ n : ℕ, Even n → (n : ZMod 2) = 0 :=
      fun n hn => (ZMod.natCast_eq_zero_iff_even).mpr hn
    have hcard1 : mb.2.card =
        (nK.support.filter (fun j : K => Odd (columnDegree j))).card := by
      rw [hmb_odd, Finset.card_subtype]
      have hsupp : n'.support = nK.support.map τIndex := by
        dsimp only [n']
        exact Finsupp.support_mapDomain_embedding τIndex nK
      rw [hsupp, Finset.filter_map, Finset.card_map]
      congr 1
      exact Finset.filter_congr fun j _ => by simp [hdτ j]
    have hcard_sum : (nK.support.filter (fun j : K => Odd (columnDegree j))).card =
        ∑ j ∈ nK.support.filter (fun j : K => Odd (columnDegree j)), nK j := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_filter, Finsupp.mem_support_iff] at hj
      obtain ⟨hsup, hodd⟩ := hj
      have hle := hnK_odd j hodd
      have hpos : 0 < nK j := Nat.pos_of_ne_zero hsup
      have hone : nK j = 1 := by omega
      rw [hone]
    have hsum_nK : nK.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) =
        ∑ j ∈ nK.support.filter (fun j : K => Odd (columnDegree j)), (nK j : ZMod 2) := by
      rw [Finsupp.sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hodd : Odd (columnDegree j)
      · rw [if_pos hodd, hodd_cast _ hodd, mul_one]
      · rw [if_neg hodd, heven_cast _ (Nat.not_odd_iff_even.mp hodd), mul_zero]
    have hcard_zmod : (mb.2.card : ZMod 2) =
        nK.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) := by
      rw [hcard1, hcard_sum, hsum_nK, Nat.cast_sum]
    rw [hcard_zmod, hparV, ← hdeg_i]
  · rw [if_neg hcond] at hif
    exact (hif rfl).elim

end HodgeAtoms
