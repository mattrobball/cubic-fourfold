module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring

public noncomputable section

open scoped BigOperators DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]

/-- The weight of a chart index: its z-power, pole order, curve class weight and a positive
integer weight of the bulk monomial. -/
noncomputable def chartIndexWeight
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {N : ℕ} {dseq : Pos → ℕ}
    (wt : ↥QW →+ ℝ) (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (i : CIdx[↥QW, dseq]) : ℝ :=
  (i.1.1.1 : ℝ) + ((i.1.1.2 : ℝ) +
    (bound i.1.2.val (chartBulkToM e i.2) : ℝ) + wt i.1.2 +
    (chartBulkToM e i.2).sum (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ))))

theorem chartWeight_properties
    {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {N : ℕ} {dseq : Pos → ℕ}
    (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    (wt : ↥QW →+ ℝ) (hwtpos : ∀ q : ↥QW, q ≠ 0 → 0 < wt q)
    (hwtfin : ∀ B : ℝ, {q : ↥QW | wt q < B}.Finite) :
    (∀ i ∈ chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup,
      0 ≤ chartIndexWeight wt e bound i) ∧
    (∀ i ∈ chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup,
      ∀ i' ∈ chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup,
      chartIndexWeight wt e bound i + chartIndexWeight wt e bound i' ≤
        chartIndexWeight wt e bound (i + i')) ∧
    (∃ δ > 0, ∀ i ∈ chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup,
      i ≠ 0 → δ ≤ chartIndexWeight wt e bound i) ∧
    (∀ B : ℝ, {i : CIdx[↥QW, dseq] |
      i ∈ chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite) := by
  classical
  have hposfin : ∀ B : ℕ, {a : Pos | a.val < B}.Finite := by
    intro B
    refine Set.Finite.of_injOn (f := fun a : Pos => a.val)
      (s := {a : Pos | a.val < B}) (t := ((Finset.range B : Finset ℕ) : Set ℕ))
      ?_ ?_ (Finset.finite_toSet (Finset.range B))
    · intro a ha
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr ha)
    · intro a _ b _ hab
      exact Subtype.ext hab
  have hjw : ∀ B : ℕ, {a : Lex (Fin N × ℕ) | (e a).val < B}.Finite := by
    intro B
    refine Set.Finite.of_injOn (f := e)
      (s := {a : Lex (Fin N × ℕ) | (e a).val < B})
      (t := {a : Pos | a.val < B}) ?_ ?_ (hposfin B)
    · intro a ha; exact ha
    · intro a _ b _ hab
      exact e.injective hab
  have hstat := HodgeAtoms.stationaryWeight_properties
    (Q := ↥QW) (J := Lex (Fin N × ℕ))
    (⊤ : AddSubmonoid ↥QW)
    (fun q : ↥QW => wt q)
    (map_zero wt)
    (fun q _ q' _ => map_add wt q q')
    (fun q _ hq => hwtpos q hq)
    (by intro B; simpa using hwtfin B)
    (fun a => (e a).val) hjw
    (fun q m => bound q.val m) hb0
    (fun q _ q' _ m m' => hsup q.val q.2 q'.val q'.2 m m')
  obtain ⟨-, hstat_add, hstat_nonneg, hstat_const, hstat_fin⟩ := hstat
  have hAlMem : ∀ i : CIdx[↥QW, dseq],
      i ∈ chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup ↔
        i.1.1.1 = 0 ∧ -(bound i.1.2.val (chartBulkToM e i.2) : ℤ) ≤ i.1.1.2 :=
    fun i => chartAllowed_mem_iff (degC := 0) e bound hb0 hsup i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hij, hik⟩ := (hAlMem i).mp hi
    have hnonneg := hstat_nonneg i.1.1.2 i.1.2 (chartBulkToM e i.2)
      ⟨trivial, hik⟩
    have hV : chartIndexWeight wt e bound i =
        (i.1.1.1 : ℝ) + ((i.1.1.2 : ℝ) +
          (bound i.1.2.val (chartBulkToM e i.2) : ℝ) + wt i.1.2 +
          (chartBulkToM e i.2).sum
            (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ)))) := rfl
    rw [hV, hij]
    norm_num
    exact hnonneg
  · intro i hi i' hi'
    obtain ⟨hij, hik⟩ := (hAlMem i).mp hi
    obtain ⟨hi'j, hi'k⟩ := (hAlMem i').mp hi'
    have hstat_h := hstat_add i.1.1.2 i.1.2 (chartBulkToM e i.2)
      i'.1.1.2 i'.1.2 (chartBulkToM e i'.2)
      ⟨trivial, hik⟩ ⟨trivial, hi'k⟩
    have hle := hstat_h.2
    have hV : chartIndexWeight wt e bound i =
        (i.1.1.1 : ℝ) + ((i.1.1.2 : ℝ) +
          (bound i.1.2.val (chartBulkToM e i.2) : ℝ) + wt i.1.2 +
          (chartBulkToM e i.2).sum
            (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ)))) := rfl
    have hV' : chartIndexWeight wt e bound i' =
        (i'.1.1.1 : ℝ) + ((i'.1.1.2 : ℝ) +
          (bound i'.1.2.val (chartBulkToM e i'.2) : ℝ) + wt i'.1.2 +
          (chartBulkToM e i'.2).sum
            (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ)))) := rfl
    have hsum' : chartIndexWeight wt e bound (i + i') =
        ((i.1.1.1 + i'.1.1.1 : ℕ) : ℝ) +
          (((i.1.1.2 + i'.1.1.2 : ℤ) : ℝ) +
            (bound (i.1.2 + i'.1.2).val
              (chartBulkToM e (i.2 + i'.2)) : ℝ) + wt (i.1.2 + i'.1.2) +
            (chartBulkToM e (i.2 + i'.2)).sum
              (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ)))) := rfl
    rw [hV, hV', hsum', hij, hi'j, chartBulkToM_add]
    have hsumval : (i.1.2 + i'.1.2).val = i.1.2.val + i'.1.2.val := rfl
    rw [hsumval]
    have hmapsum : (chartBulkToM e i.2 + chartBulkToM e i'.2).sum
          (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ))) =
        (chartBulkToM e i.2).sum (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ))) +
        (chartBulkToM e i'.2).sum (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ))) := by
      exact Finsupp.sum_add_index' (fun a => by simp) (fun a b c => by
        rw [Nat.cast_add, add_mul])
    have hle' := hle
    dsimp only at hle'
    rw [hsumval, map_add, hmapsum] at hle'
    rw [map_add, hmapsum]
    push_cast at hle'
    push_cast
    linarith
  · obtain ⟨δ, hδ, hbound⟩ := hstat_const
    refine ⟨δ, hδ, ?_⟩
    intro i hi hine
    obtain ⟨hij, hik⟩ := (hAlMem i).mp hi
    have hne : (i.1.1.2, i.1.2, chartBulkToM e i.2) ≠ (0, 0, 0) := by
      intro h0
      have hk0 : i.1.1.2 = 0 := congrArg Prod.fst h0
      have hqs : (i.1.2, chartBulkToM e i.2) = (0, 0) := congrArg Prod.snd h0
      have hq0 : i.1.2 = 0 := congrArg Prod.fst hqs
      have hm0 : chartBulkToM e i.2 = 0 := congrArg Prod.snd hqs
      have hb0' : i.2 = 0 := by
        apply chartBulkToM_injective (d := dseq) e
        rw [hm0]
        symm
        exact chartBulkToM_zero (d := dseq) e
      apply hine
      refine Prod.ext ?_ ?_
      · refine Prod.ext ?_ ?_
        · refine Prod.ext ?_ ?_
          · exact hij
          · exact hk0
        · exact hq0
      · simpa using hb0'
    have hle := hbound i.1.1.2 i.1.2 (chartBulkToM e i.2)
      ⟨trivial, hik⟩ hne
    have hV : chartIndexWeight wt e bound i =
        (i.1.1.1 : ℝ) + ((i.1.1.2 : ℝ) +
          (bound i.1.2.val (chartBulkToM e i.2) : ℝ) + wt i.1.2 +
          (chartBulkToM e i.2).sum
            (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ)))) := rfl
    rw [hV, hij]
    norm_num
    exact hle
  · intro B
    obtain ⟨Nup, hBN⟩ := exists_nat_gt B
    let P : Finset (↥QW × (Lex (Fin N × ℕ) →₀ ℕ)) := (hstat_fin B).toFinset
    let T : Finset (ℤ × (↥QW × (Lex (Fin N × ℕ) →₀ ℕ))) :=
      P.biUnion fun p =>
        (Finset.Icc (-(bound p.1.val p.2 : ℤ)) ((Nup : ℤ) - 1)).image
          (fun k => (k, p))
    refine Set.Finite.of_injOn
      (f := fun i : CIdx[↥QW, dseq] =>
        (i.1.1.2, (i.1.2, chartBulkToM e i.2)))
      (s := {i : CIdx[↥QW, dseq] |
        i ∈ chartAllowed (dseq := dseq) (degC := 0) e bound hb0 hsup ∧
          chartIndexWeight wt e bound i < B})
      (t := ((T : Finset _) : Set _)) ?_ ?_ (Finset.finite_toSet T)
    · intro i hi
      obtain ⟨hiAl, hiB⟩ := hi
      obtain ⟨hij, hik⟩ := (hAlMem i).mp hiAl
      have hmemP : (i.1.2, chartBulkToM e i.2) ∈ P := by
        refine (hstat_fin B).mem_toFinset.mpr ⟨i.1.1.2, ⟨trivial, hik⟩, ?_⟩
        have hV : chartIndexWeight wt e bound i =
            (i.1.1.1 : ℝ) + ((i.1.1.2 : ℝ) +
              (bound i.1.2.val (chartBulkToM e i.2) : ℝ) + wt i.1.2 +
              (chartBulkToM e i.2).sum
                (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ)))) := rfl
        rw [hV, hij] at hiB
        have hbound_nn : (0 : ℝ) ≤ (bound i.1.2.val (chartBulkToM e i.2) : ℝ) :=
          Nat.cast_nonneg _
        have hwt_nn : 0 ≤ wt i.1.2 := by
          by_cases hq : i.1.2 = 0
          · rw [hq, map_zero]
          · exact (hwtpos i.1.2 hq).le
        have hsum_nn : (0 : ℝ) ≤ (chartBulkToM e i.2).sum
            (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ))) := by
          rw [Finsupp.sum]
          apply Finset.sum_nonneg
          intro a ha
          exact mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg zero_le_one (Nat.cast_nonneg _))
        norm_num at hiB
        linarith
      refine Finset.mem_coe.mpr ?_
      refine Finset.mem_biUnion.mpr ⟨(i.1.2, chartBulkToM e i.2), hmemP, ?_⟩
      refine Finset.mem_image.mpr ⟨i.1.1.2, ?_, rfl⟩
      rw [Finset.mem_Icc]
      refine ⟨hik, ?_⟩
      have hlt : (i.1.1.2 : ℝ) < (Nup : ℝ) := by
        have hV : chartIndexWeight wt e bound i =
            (i.1.1.1 : ℝ) + ((i.1.1.2 : ℝ) +
              (bound i.1.2.val (chartBulkToM e i.2) : ℝ) + wt i.1.2 +
              (chartBulkToM e i.2).sum
                (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ)))) := rfl
        rw [hV, hij] at hiB
        have hbound_nn : (0 : ℝ) ≤ (bound i.1.2.val (chartBulkToM e i.2) : ℝ) :=
          Nat.cast_nonneg _
        have hwt_nn : 0 ≤ wt i.1.2 := by
          by_cases hq : i.1.2 = 0
          · rw [hq, map_zero]
          · exact (hwtpos i.1.2 hq).le
        have hsum_nn : (0 : ℝ) ≤ (chartBulkToM e i.2).sum
            (fun a n => (n : ℝ) * (1 + ((e a).val : ℝ))) := by
          rw [Finsupp.sum]
          apply Finset.sum_nonneg
          intro a ha
          exact mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg zero_le_one (Nat.cast_nonneg _))
        norm_num at hiB
        linarith
      have hltZ : i.1.1.2 < (Nup : ℤ) := by exact_mod_cast hlt
      omega
    · intro i hi i' hi' heq
      obtain ⟨hiAl, -⟩ := hi
      obtain ⟨hi'Al, -⟩ := hi'
      have hij : i.1.1.1 = 0 := (hAlMem i).mp hiAl |>.1
      have hi'j : i'.1.1.1 = 0 := (hAlMem i').mp hi'Al |>.1
      have hk : i.1.1.2 = i'.1.1.2 := congrArg Prod.fst heq
      have hrest := congrArg Prod.snd heq
      have hq : i.1.2 = i'.1.2 := congrArg Prod.fst hrest
      have hm : chartBulkToM e i.2 = chartBulkToM e i'.2 := congrArg Prod.snd hrest
      have hb : i.2 = i'.2 := chartBulkToM_injective (d := dseq) e hm
      refine Prod.ext ?_ ?_
      · refine Prod.ext ?_ ?_
        · refine Prod.ext ?_ ?_
          · exact hij.trans hi'j.symm
          · exact hk
        · exact hq
      · exact hb

end HodgeAtoms
