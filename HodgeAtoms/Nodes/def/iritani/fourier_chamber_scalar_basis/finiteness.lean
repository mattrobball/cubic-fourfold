module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

public section

namespace HodgeAtoms

/-- The negative of a bulk weight of a sub-monomial `m₁ ≤ m` is at most the absolute bulk
weight of `m`. -/
theorem fourierBulk_neg_sum_le {J : Type} {theta : J → ℤ} {m m₁ : J →₀ ℕ}
    (h : m₁ ≤ m) :
    -(m₁.sum fun j e => (e : ℤ) * theta j) ≤ m.sum fun j e => (e : ℤ) * |theta j| := by
  have hpt : ∀ j, m₁ j ≤ m j := fun j => h j
  have hsupp : m₁.support ⊆ m.support := by
    intro j hj
    have hj0 : m₁ j ≠ 0 := Finsupp.mem_support_iff.mp hj
    exact Finsupp.mem_support_iff.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hj0) (hpt j)).ne'
  have h1 : (0 : ℤ) ≤ (m₁.sum fun j e => (e : ℤ) * |theta j|) +
      (m₁.sum fun j e => (e : ℤ) * theta j) := by
    have heq : (m₁.sum fun j e => (e : ℤ) * |theta j|) +
        (m₁.sum fun j e => (e : ℤ) * theta j) =
        ∑ j ∈ m₁.support, ((m₁ j : ℤ) * |theta j| + (m₁ j : ℤ) * theta j) := by
      rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    rw [heq]
    apply Finset.sum_nonneg
    intro j _
    have hfactor : (m₁ j : ℤ) * |theta j| + (m₁ j : ℤ) * theta j =
        (m₁ j : ℤ) * (|theta j| + theta j) := by ring
    rw [hfactor]
    exact mul_nonneg (Int.natCast_nonneg _) (by linarith [neg_abs_le (theta j)])
  have h2 : (m₁.sum fun j e => (e : ℤ) * |theta j|) ≤
      (m.sum fun j e => (e : ℤ) * |theta j|) := by
    have hstep₁ : (m₁.sum fun j e => (e : ℤ) * |theta j|) ≤
        ∑ j ∈ m₁.support, (m j : ℤ) * |theta j| := by
      rw [Finsupp.sum]
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpt j) (abs_nonneg _)
    have hstep₂ : (∑ j ∈ m₁.support, (m j : ℤ) * |theta j|) ≤
        (m.sum fun j e => (e : ℤ) * |theta j|) := by
      rw [Finsupp.sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsupp
        (fun j _ _ => mul_nonneg (Int.natCast_nonneg _) (abs_nonneg _))
    exact le_trans hstep₁ hstep₂
  linarith

/-- Only finitely many bulk monomials lie below a given monomial. -/
theorem fourierFinsupp_le_finite {J : Type} (m : J →₀ ℕ) :
    {m₁ : J →₀ ℕ | m₁ ≤ m}.Finite := by
  classical
  have hsub : {m₁ : J →₀ ℕ | m₁ ≤ m} ⊆ Prod.fst '' ((Finset.antidiagonal m) : Set ((J →₀ ℕ) × (J →₀ ℕ))) := by
    intro m₁ hm₁
    have hsum : m₁ + (m - m₁) = m := by
      ext j
      have hj : m₁ j ≤ m j := hm₁ j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    exact ⟨(m₁, m - m₁), Finset.mem_antidiagonal.mpr hsum, rfl⟩
  exact Set.Finite.subset ((Finset.finite_toSet _).image Prod.fst) hsub

/-- Finiteness at high level: given `l` and a weight bound `B`, there is a level `k₀` such that
no element of level `k₀` (with respect to two nonzero shifts `s`, `q` in the cone) has weight
at most `B` and sends `l` into the second cone under `lam`. -/
theorem fourierChamberFrame_level_finiteness
    {L J : Type} [AddCommGroup L] [LinearOrder J] {C E : AddSubmonoid L}
    {s q : L} (hs : s ∈ C) (hq : q ∈ C) (hs0 : s ≠ 0) (hq0 : q ≠ 0)
    {e : L →+ ℝ} (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    {weight : L →+ ℤ} {lam : L →+ L × ℤ}
    (hE : ∀ (l : L) (B : ℤ), {d | d ∈ C ∧ weight d ≤ B ∧ l - (lam d).1 ∈ E}.Finite)
    (l : L) (B : ℤ) :
    ∃ k₀ : ℕ, ∀ d : L, (∃ i j : ℕ, k₀ ≤ i + j ∧ d - (i • s + j • q) ∈ C) →
      weight d ≤ B → l - (lam d).1 ∈ E → False := by
  classical
  set m₀ : ℝ := min (e s) (e q) with hm₀def
  have hm₀ : 0 < m₀ := lt_min (he s hs hs0) (he q hq hq0)
  have hbound : ∀ (k : ℕ) (d : L),
      (∃ i j : ℕ, k ≤ i + j ∧ d - (i • s + j • q) ∈ C) → (k : ℝ) * m₀ ≤ e d := by
    intro k d hd
    obtain ⟨i, j, hij, hdC⟩ := hd
    have hdeq : d = (d - (i • s + j • q)) + (i • s + j • q) := by abel
    have he_nonneg : 0 ≤ e (d - (i • s + j • q)) := by
      by_cases h0 : d - (i • s + j • q) = 0
      · rw [h0, map_zero]
      · exact (he _ hdC h0).le
    have heeq : e d = e (d - (i • s + j • q)) + (i : ℝ) * e s + (j : ℝ) * e q := by
      calc e d = e ((d - (i • s + j • q)) + (i • s + j • q)) := by rw [sub_add_cancel]
        _ = e (d - (i • s + j • q)) + (i : ℝ) * e s + (j : ℝ) * e q := by
          rw [map_add, map_add, map_nsmul, map_nsmul]
          simp only [nsmul_eq_mul]
          ring
    have hkj : (k : ℝ) ≤ (i : ℝ) + (j : ℝ) := by exact_mod_cast hij
    have hstep₁ : (k : ℝ) * m₀ ≤ ((i : ℝ) + (j : ℝ)) * m₀ :=
      mul_le_mul_of_nonneg_right hkj hm₀.le
    have hstep₂ : ((i : ℝ) + (j : ℝ)) * m₀ ≤ (i : ℝ) * e s + (j : ℝ) * e q := by
      have h1 : (i : ℝ) * m₀ ≤ (i : ℝ) * e s :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      have h2 : (j : ℝ) * m₀ ≤ (j : ℝ) * e q :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have heq2 : ((i : ℝ) + (j : ℝ)) * m₀ = (i : ℝ) * m₀ + (j : ℝ) * m₀ := by ring
      rw [heq2]
      exact add_le_add h1 h2
    linarith
  set Sfin : Finset L := (hE l B).toFinset with hSfin
  refine ⟨(∑ d ∈ Sfin, Nat.ceil (e d / m₀)) + 1, ?_⟩
  intro d hdlev hwB hlE
  have hdC : d ∈ C := by
    obtain ⟨i, j, -, hdC'⟩ := hdlev
    have hdeq : d = (d - (i • s + j • q)) + (i • s + j • q) := by abel
    rw [hdeq]
    exact add_mem hdC' (add_mem (nsmul_mem hs i) (nsmul_mem hq j))
  have hdS : d ∈ Sfin := by
    rw [hSfin, Set.Finite.mem_toFinset]
    exact ⟨hdC, hwB, hlE⟩
  have hk := hbound _ d hdlev
  have hceil_le : Nat.ceil (e d / m₀) ≤ ∑ d' ∈ Sfin, Nat.ceil (e d' / m₀) :=
    Finset.single_le_sum (f := fun d' : L => Nat.ceil (e d' / m₀)) (fun _ _ => Nat.zero_le _) hdS
  have hle : e d / m₀ ≤ (Nat.ceil (e d / m₀) : ℝ) := Nat.le_ceil _
  have hk₀lt : ((∑ d' ∈ Sfin, Nat.ceil (e d' / m₀)) + 1 : ℕ) >
      Nat.ceil (e d / m₀) := by omega
  have hk₀le : (((∑ d' ∈ Sfin, Nat.ceil (e d' / m₀)) + 1 : ℕ) : ℝ) ≤ e d / m₀ := by
    rw [le_div_iff₀ hm₀]
    push_cast
    push_cast at hk
    linarith [hk]
  have hcast : (Nat.ceil (e d / m₀) : ℝ) <
      (((∑ d' ∈ Sfin, Nat.ceil (e d' / m₀)) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hk₀lt
  exact lt_irrefl _ (hk₀le.trans_lt (hle.trans_lt hcast))

/-- Pairs of chamber-scalar indices on `L` adding to a fixed target, with both factors
nonzero, are finite: the first index lies in a finite sublevel set of `e`. -/
theorem fourierChamberFrame_chamber_pair_finite
    {L J : Type} [AddCommGroup L] [LinearOrder J] {C : AddSubmonoid L} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {c c' : L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : ∀ d m, d ∉ C → c d m = 0) (hc' : ∀ d m, d ∉ C → c' d m = 0)
    (l : L) (m : J →₀ ℕ) :
    {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) | p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧
      c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0}.Finite := by
  classical
  have he_nonneg : ∀ d ∈ C, 0 ≤ e d := by
    intro d hd
    by_cases h0 : d = 0
    · rw [h0, map_zero]
    · exact (he d hd h0).le
  have hDfin : {d : L | d ∈ C ∧ e d < e l + 1}.Finite := hfin (e l + 1)
  have hsub : {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) | p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧
        c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0} ⊆
      (fun q : L × (J →₀ ℕ) => (q, (l - q.1, m - q.2))) ''
        ({d : L | d ∈ C ∧ e d < e l + 1} ×ˢ {m₁ : J →₀ ℕ | m₁ ≤ m}) := by
    rintro p ⟨hsuml, hsumm, hcne, hc'ne⟩
    have hd1C : p.1.1 ∈ C := by
      by_contra hnot
      exact hcne (hc _ _ hnot)
    have hd2C : p.2.1 ∈ C := by
      by_contra hnot
      exact hc'ne (hc' _ _ hnot)
    have hele : e p.1.1 < e l + 1 := by
      have heeq : e l = e p.1.1 + e p.2.1 := by
        rw [← hsuml, map_add]
      have h2 := he_nonneg p.2.1 hd2C
      linarith
    have hm1le : p.1.2 ≤ m := by
      intro j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply] at hj
      omega
    refine ⟨(p.1.1, p.1.2), ⟨⟨hd1C, hele⟩, hm1le⟩, ?_⟩
    show ((p.1.1, p.1.2), (l - p.1.1, m - p.1.2)) = p
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [← hsuml]; abel
    · ext j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hj ⊢
      omega
  exact Set.Finite.subset ((hDfin.prod (fourierFinsupp_le_finite m)).image _) hsub

/-- The convolution of two chamber-supported scalar families on `L` exists. -/
theorem fourierChamberFrame_convolution_exists
    {L J : Type} [AddCommGroup L] [LinearOrder J] {C : AddSubmonoid L} {e : L →+ ℝ}
    {theta : J → ℤ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {c c' : L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : ∀ d m, d ∉ C → c d m = 0) (hc' : ∀ d m, d ∉ C → c' d m = 0) :
    ∃ cc : L → (J →₀ ℕ) → Polynomial ℂ,
      FourierChamberScalarAction (H := ℂ) theta c c' cc := by
  classical
  refine ⟨fun l m => ∑ᶠ p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)),
    (if p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
      bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
        ((c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2)
    else 0), ?_⟩
  refine fourierChamberScalarAction_of_spec theta c c' _ ?_
  intro l m
  refine ⟨?_, rfl⟩
  refine Set.Finite.subset
    (fourierChamberFrame_chamber_pair_finite he hfin hc hc' l m) ?_
  intro p hp
  rw [Function.mem_support] at hp
  by_cases hcond : p.1.1 + p.2.1 = l ∧ p.1.2 + p.2.2 = m ∧
      (∀ j, Odd (theta j) → m j ≤ 1)
  · rw [if_pos hcond] at hp
    have hmul : (c p.1.1 p.1.2).map (algebraMap ℂ ℂ) * c' p.2.1 p.2.2 ≠ 0 := by
      intro h0
      apply hp
      rw [h0, smul_zero]
    obtain ⟨hc1, hc2⟩ := mul_ne_zero_iff.mp hmul
    exact ⟨hcond.1, hcond.2.1, fun h0 => hc1 (by rw [h0, Polynomial.map_zero]), hc2⟩
  · rw [if_neg hcond] at hp
    exact absurd hp (by simp)

/-- Triples of chamber indices on `L × ℤ` adding to a fixed target, with all factors
nonzero, are finite. -/
theorem fourierChamberFrame_chamber_triple_finite
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {e : L →+ ℝ} {theta : J → ℤ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {α β : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {v : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (hα : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → α x m = 0)
    (hβ : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → β x m = 0)
    (hv : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → v x m = 0)
    (x : L × ℤ) (m : J →₀ ℕ) :
    {t : ((L × ℤ) × (J →₀ ℕ)) × (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) |
      t.1.1 + t.2.1.1 + t.2.2.1 = x ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      α t.1.1 t.1.2 ≠ 0 ∧ β t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0}.Finite := by
  classical
  have he_nonneg : ∀ d ∈ C, 0 ≤ e d := by
    intro d hd
    by_cases h0 : d = 0
    · rw [h0, map_zero]
    · exact (he d hd h0).le
  have hXfin : {p : L × ℤ | p.2 = 0 ∧ p.1 ∈ C ∧ e p.1 < e x.1 + 1}.Finite := by
    refine Set.Finite.subset ((hfin (e x.1 + 1)).image (fun d : L => (d, (0 : ℤ)))) ?_
    rintro p ⟨hp2, hp1C, hpe⟩
    exact ⟨p.1, ⟨hp1C, hpe⟩, Prod.ext rfl hp2.symm⟩
  have hsub : {t : ((L × ℤ) × (J →₀ ℕ)) × (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) |
        t.1.1 + t.2.1.1 + t.2.2.1 = x ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
        α t.1.1 t.1.2 ≠ 0 ∧ β t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0} ⊆
      (fun q : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)) =>
        (q.1, q.2, (x - q.1.1 - q.2.1, m - q.1.2 - q.2.2))) ''
        (({p : L × ℤ | p.2 = 0 ∧ p.1 ∈ C ∧ e p.1 < e x.1 + 1} ×ˢ
          {m₁ : J →₀ ℕ | m₁ ≤ m}) ×ˢ
          ({p : L × ℤ | p.2 = 0 ∧ p.1 ∈ C ∧ e p.1 < e x.1 + 1} ×ˢ
            {m₁ : J →₀ ℕ | m₁ ≤ m})) := by
    rintro t ⟨hsumx, hsumm, hαne, hβne, hvne⟩
    have hsupp1 : t.1.1.2 = 0 ∧ t.1.1.1 ∈ C := by
      constructor
      · by_contra hnot
        exact hαne (hα _ _ (Or.inl hnot))
      · by_contra hnot
        exact hαne (hα _ _ (Or.inr hnot))
    have hsupp2 : t.2.1.1.2 = 0 ∧ t.2.1.1.1 ∈ C := by
      constructor
      · by_contra hnot
        exact hβne (hβ _ _ (Or.inl hnot))
      · by_contra hnot
        exact hβne (hβ _ _ (Or.inr hnot))
    have hsupp3 : t.2.2.1.2 = 0 ∧ t.2.2.1.1 ∈ C := by
      constructor
      · by_contra hnot
        exact hvne (hv _ _ (Or.inl hnot))
      · by_contra hnot
        exact hvne (hv _ _ (Or.inr hnot))
    have hfst : t.1.1.1 + t.2.1.1.1 + t.2.2.1.1 = x.1 := congrArg Prod.fst hsumx
    have hsnd : t.1.1.2 + t.2.1.1.2 + t.2.2.1.2 = x.2 := congrArg Prod.snd hsumx
    have hele1 : e t.1.1.1 < e x.1 + 1 := by
      have heeq : e x.1 = e t.1.1.1 + e t.2.1.1.1 + e t.2.2.1.1 := by
        rw [← hfst, map_add, map_add]
      have h2 := he_nonneg _ hsupp2.2
      have h3 := he_nonneg _ hsupp3.2
      linarith
    have hele2 : e t.2.1.1.1 < e x.1 + 1 := by
      have heeq : e x.1 = e t.1.1.1 + e t.2.1.1.1 + e t.2.2.1.1 := by
        rw [← hfst, map_add, map_add]
      have h1 := he_nonneg _ hsupp1.2
      have h3 := he_nonneg _ hsupp3.2
      linarith
    have hm1le : t.1.2 ≤ m := by
      intro j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply] at hj
      omega
    have hm2le : t.2.1.2 ≤ m := by
      intro j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply] at hj
      omega
    refine ⟨((t.1.1, t.1.2), (t.2.1.1, t.2.1.2)),
      ⟨⟨⟨hsupp1.1, hsupp1.2, hele1⟩, hm1le⟩, ⟨⟨hsupp2.1, hsupp2.2, hele2⟩, hm2le⟩⟩, ?_⟩
    show ((t.1.1, t.1.2), (t.2.1.1, t.2.1.2), (x - t.1.1 - t.2.1.1, m - t.1.2 - t.2.1.2)) = t
    refine Prod.ext (Prod.ext rfl rfl) (Prod.ext (Prod.ext rfl rfl) (Prod.ext ?_ ?_))
    · refine Prod.ext ?_ ?_
      · show x.1 - t.1.1.1 - t.2.1.1.1 = t.2.2.1.1
        rw [← hfst]; abel
      · show x.2 - t.1.1.2 - t.2.1.1.2 = t.2.2.1.2
        rw [← hsnd]; abel
    · ext j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hj ⊢
      omega
  exact Set.Finite.subset
    (((hXfin.prod (fourierFinsupp_le_finite m)).prod
      (hXfin.prod (fourierFinsupp_le_finite m))).image _) hsub

/-- Pairs of `lam`-preimages of a fixed target, with both scalar factors nonzero and
homogeneous of fixed weights, are finite. -/
theorem fourierChamberFrame_lam_pair_finite
    {L J : Type} [AddCommGroup L] [LinearOrder J] {C E : AddSubmonoid L} {e : L →+ ℝ}
    {weight : L →+ ℤ} {theta : J → ℤ} {lam : L →+ L × ℤ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (hE : ∀ (l : L) (B : ℤ), {d | d ∈ C ∧ weight d ≤ B ∧ l - (lam d).1 ∈ E}.Finite)
    {u u' : ℤ} {c c' : L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : FourierChamberScalarWeight (C : Set L) weight theta u c)
    (hc' : FourierChamberScalarWeight (C : Set L) weight theta u' c')
    (x : L × ℤ) (m : J →₀ ℕ) :
    {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) | lam p.1.1 + lam p.2.1 = x ∧
      p.1.2 + p.2.2 = m ∧ c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0}.Finite := by
  classical
  have he_nonneg : ∀ d ∈ C, 0 ≤ e d := by
    intro d hd
    by_cases h0 : d = 0
    · rw [h0, map_zero]
    · exact (he d hd h0).le
  have hc_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u c).mp hc
  have hc'_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u' c').mp hc'
  set T : ℤ := m.sum fun j e => (e : ℤ) * |theta j| with hTdef
  have hbound_c : ∀ (d : L) (mm : J →₀ ℕ), mm ≤ m → c d mm ≠ 0 →
      d ∈ C ∧ weight d ≤ u + T := by
    intro d mm hmm hne
    have hdC : d ∈ C := by
      by_contra hnot
      exact hne (hc_iff.1 d mm (Or.inl hnot))
    have hex : ∃ k, (c d mm).coeff k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (Polynomial.ext fun k => by simp [hcon k])
    obtain ⟨k, hk⟩ := hex
    have hEq := hc_iff.2 d mm k hk
    have hle1 : weight d ≤ u - (mm.sum fun j e => (e : ℤ) * theta j) := by
      have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
      linarith
    have hle2 : -(mm.sum fun j e => (e : ℤ) * theta j) ≤ T :=
      fourierBulk_neg_sum_le hmm
    exact ⟨hdC, by linarith⟩
  have hbound_c' : ∀ (d : L) (mm : J →₀ ℕ), mm ≤ m → c' d mm ≠ 0 →
      d ∈ C ∧ weight d ≤ u' + T := by
    intro d mm hmm hne
    have hdC : d ∈ C := by
      by_contra hnot
      exact hne (hc'_iff.1 d mm (Or.inl hnot))
    have hex : ∃ k, (c' d mm).coeff k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (Polynomial.ext fun k => by simp [hcon k])
    obtain ⟨k, hk⟩ := hex
    have hEq := hc'_iff.2 d mm k hk
    have hle1 : weight d ≤ u' - (mm.sum fun j e => (e : ℤ) * theta j) := by
      have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
      linarith
    have hle2 : -(mm.sum fun j e => (e : ℤ) * theta j) ≤ T :=
      fourierBulk_neg_sum_le hmm
    exact ⟨hdC, by linarith⟩
  have hsub : {p : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) | lam p.1.1 + lam p.2.1 = x ∧
        p.1.2 + p.2.2 = m ∧ c p.1.1 p.1.2 ≠ 0 ∧ c' p.2.1 p.2.2 ≠ 0} ⊆
      ((⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧ x.1 - (lam d).1 ∈ E},
          {d : L | d ∈ C ∧ e d < e s + 1}) ×ˢ {m₁ : J →₀ ℕ | m₁ ≤ m}) ×ˢ
        ((⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧ x.1 - (lam d).1 ∈ E},
            {d : L | d ∈ C ∧ e d < e s + 1}) ×ˢ {m₁ : J →₀ ℕ | m₁ ≤ m}) := by
    rintro p ⟨hlamx, hsumm, hcne, hc'ne⟩
    have hm1le : p.1.2 ≤ m := by
      intro j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply] at hj
      omega
    have hm2le : p.2.2 ≤ m := by
      intro j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply] at hj
      omega
    obtain ⟨hd1C, hd1w⟩ := hbound_c _ _ hm1le hcne
    obtain ⟨hd2C, hd2w⟩ := hbound_c' _ _ hm2le hc'ne
    have hsS : p.1.1 + p.2.1 ∈
        {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧ x.1 - (lam d).1 ∈ E} := by
      have hlam_eq : lam (p.1.1 + p.2.1) = x := by
        rw [map_add]; exact hlamx
      refine ⟨add_mem hd1C hd2C, ?_, ?_⟩
      · rw [map_add]; linarith
      · rw [hlam_eq, sub_self]; exact zero_mem E
    have hd1D : p.1.1 ∈ ⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧
        x.1 - (lam d).1 ∈ E}, {d : L | d ∈ C ∧ e d < e s + 1} := by
      refine Set.mem_biUnion hsS ⟨hd1C, ?_⟩
      have heeq : e (p.1.1 + p.2.1) = e p.1.1 + e p.2.1 := map_add e _ _
      have h2 := he_nonneg _ hd2C
      linarith
    have hd2D : p.2.1 ∈ ⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧
        x.1 - (lam d).1 ∈ E}, {d : L | d ∈ C ∧ e d < e s + 1} := by
      refine Set.mem_biUnion hsS ⟨hd2C, ?_⟩
      have heeq : e (p.1.1 + p.2.1) = e p.1.1 + e p.2.1 := map_add e _ _
      have h1 := he_nonneg _ hd1C
      linarith
    exact ⟨⟨hd1D, hm1le⟩, ⟨hd2D, hm2le⟩⟩
  have hDfin : (⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧
        x.1 - (lam d).1 ∈ E}, {d : L | d ∈ C ∧ e d < e s + 1}).Finite :=
    (hE x.1 _).biUnion (fun s _ => hfin (e s + 1))
  exact Set.Finite.subset
    ((hDfin.prod (fourierFinsupp_le_finite m)).prod
      (hDfin.prod (fourierFinsupp_le_finite m))) hsub

/-- Triples of a reindexed scalar pair and a second-target input adding to a fixed target,
with all factors nonzero, are finite. -/
theorem fourierChamberFrame_lam_triple_finite
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C E : AddSubmonoid L} {e : L →+ ℝ} {weight : L →+ ℤ} {theta : J → ℤ}
    {lam : L →+ L × ℤ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (hE : ∀ (l : L) (B : ℤ), {d | d ∈ C ∧ weight d ≤ B ∧ l - (lam d).1 ∈ E}.Finite)
    {u u' : ℤ} {c c' : L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : FourierChamberScalarWeight (C : Set L) weight theta u c)
    (hc' : FourierChamberScalarWeight (C : Set L) weight theta u' c')
    {rc rc' : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    (hrc : FourierCoefficientReindex (fun l : L => lam l) c rc)
    (hrc' : FourierCoefficientReindex (fun l : L => lam l) c' rc')
    {v : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (hv : ∀ x m, x.1 ∉ E → v x m = 0)
    (x : L × ℤ) (m : J →₀ ℕ) :
    {t : ((L × ℤ) × (J →₀ ℕ)) × (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) |
      t.1.1 + t.2.1.1 + t.2.2.1 = x ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
      rc t.1.1 t.1.2 ≠ 0 ∧ rc' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0}.Finite := by
  classical
  have he_nonneg : ∀ d ∈ C, 0 ≤ e d := by
    intro d hd
    by_cases h0 : d = 0
    · rw [h0, map_zero]
    · exact (he d hd h0).le
  have hc_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u c).mp hc
  have hc'_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u' c').mp hc'
  set T : ℤ := m.sum fun j e => (e : ℤ) * |theta j| with hTdef
  have hbound_c : ∀ (d : L) (mm : J →₀ ℕ), mm ≤ m → c d mm ≠ 0 →
      d ∈ C ∧ weight d ≤ u + T := by
    intro d mm hmm hne
    have hdC : d ∈ C := by
      by_contra hnot
      exact hne (hc_iff.1 d mm (Or.inl hnot))
    have hex : ∃ k, (c d mm).coeff k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (Polynomial.ext fun k => by simp [hcon k])
    obtain ⟨k, hk⟩ := hex
    have hEq := hc_iff.2 d mm k hk
    have hle1 : weight d ≤ u - (mm.sum fun j e => (e : ℤ) * theta j) := by
      have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
      linarith
    have hle2 : -(mm.sum fun j e => (e : ℤ) * theta j) ≤ T :=
      fourierBulk_neg_sum_le hmm
    exact ⟨hdC, by linarith⟩
  have hbound_c' : ∀ (d : L) (mm : J →₀ ℕ), mm ≤ m → c' d mm ≠ 0 →
      d ∈ C ∧ weight d ≤ u' + T := by
    intro d mm hmm hne
    have hdC : d ∈ C := by
      by_contra hnot
      exact hne (hc'_iff.1 d mm (Or.inl hnot))
    have hex : ∃ k, (c' d mm).coeff k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hne (Polynomial.ext fun k => by simp [hcon k])
    obtain ⟨k, hk⟩ := hex
    have hEq := hc'_iff.2 d mm k hk
    have hle1 : weight d ≤ u' - (mm.sum fun j e => (e : ℤ) * theta j) := by
      have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
      linarith
    have hle2 : -(mm.sum fun j e => (e : ℤ) * theta j) ≤ T :=
      fourierBulk_neg_sum_le hmm
    exact ⟨hdC, by linarith⟩
  have hsub : {t : ((L × ℤ) × (J →₀ ℕ)) × (((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ))) |
        t.1.1 + t.2.1.1 + t.2.2.1 = x ∧ t.1.2 + t.2.1.2 + t.2.2.2 = m ∧
        rc t.1.1 t.1.2 ≠ 0 ∧ rc' t.2.1.1 t.2.1.2 ≠ 0 ∧ v t.2.2.1 t.2.2.2 ≠ 0} ⊆
      (fun q : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        ((lam q.1.1, q.1.2), (lam q.2.1, q.2.2), (x - lam q.1.1 - lam q.2.1, m - q.1.2 - q.2.2))) ''
        ((⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧ x.1 - (lam d).1 ∈ E},
            {d : L | d ∈ C ∧ e d < e s + 1}) ×ˢ {m₁ : J →₀ ℕ | m₁ ≤ m}) ×ˢ
          ((⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧ x.1 - (lam d).1 ∈ E},
              {d : L | d ∈ C ∧ e d < e s + 1}) ×ˢ {m₁ : J →₀ ℕ | m₁ ≤ m}) := by
    rintro t ⟨hsumx, hsumm, hrcne, hrc'ne, hvne⟩
    have hm1le : t.1.2 ≤ m := by
      intro j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply] at hj
      omega
    have hm2le : t.2.1.2 ≤ m := by
      intro j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply] at hj
      omega
    obtain ⟨d₁, hd₁lam, hd₁ne⟩ : ∃ d, lam d = t.1.1 ∧ c d t.1.2 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hrcne (fourierCoefficientReindex_eq_zero hrc _ _ hcon)
    obtain ⟨d₂, hd₂lam, hd₂ne⟩ : ∃ d, lam d = t.2.1.1 ∧ c' d t.2.1.2 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hrc'ne (fourierCoefficientReindex_eq_zero hrc' _ _ hcon)
    obtain ⟨hd₁C, hd₁w⟩ := hbound_c _ _ hm1le hd₁ne
    obtain ⟨hd₂C, hd₂w⟩ := hbound_c' _ _ hm2le hd₂ne
    have hvE : t.2.2.1.1 ∈ E := by
      by_contra hnot
      exact hvne (hv _ _ hnot)
    have hfst : t.1.1.1 + t.2.1.1.1 + t.2.2.1.1 = x.1 := congrArg Prod.fst hsumx
    have hsnd : t.1.1.2 + t.2.1.1.2 + t.2.2.1.2 = x.2 := congrArg Prod.snd hsumx
    have hsS : d₁ + d₂ ∈
        {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧ x.1 - (lam d).1 ∈ E} := by
      have hlam_eq : (lam (d₁ + d₂)).1 = t.1.1.1 + t.2.1.1.1 := by
        have h : lam (d₁ + d₂) = t.1.1 + t.2.1.1 := by rw [map_add, hd₁lam, hd₂lam]
        exact congrArg Prod.fst h
      refine ⟨add_mem hd₁C hd₂C, ?_, ?_⟩
      · rw [map_add]; linarith
      · have heq : x.1 - (lam (d₁ + d₂)).1 = t.2.2.1.1 := by
          rw [hlam_eq, ← hfst]; abel
        rw [heq]; exact hvE
    have hd₁D : d₁ ∈ ⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧
        x.1 - (lam d).1 ∈ E}, {d : L | d ∈ C ∧ e d < e s + 1} := by
      refine Set.mem_biUnion hsS ⟨hd₁C, ?_⟩
      have heeq : e (d₁ + d₂) = e d₁ + e d₂ := map_add e _ _
      have h2 := he_nonneg _ hd₂C
      linarith
    have hd₂D : d₂ ∈ ⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧
        x.1 - (lam d).1 ∈ E}, {d : L | d ∈ C ∧ e d < e s + 1} := by
      refine Set.mem_biUnion hsS ⟨hd₂C, ?_⟩
      have heeq : e (d₁ + d₂) = e d₁ + e d₂ := map_add e _ _
      have h1 := he_nonneg _ hd₁C
      linarith
    refine ⟨((d₁, t.1.2), (d₂, t.2.1.2)), ⟨⟨hd₁D, hm1le⟩, ⟨hd₂D, hm2le⟩⟩, ?_⟩
    show ((lam d₁, t.1.2), (lam d₂, t.2.1.2), (x - lam d₁ - lam d₂, m - t.1.2 - t.2.1.2)) = t
    refine Prod.ext (Prod.ext hd₁lam rfl) (Prod.ext (Prod.ext hd₂lam rfl) (Prod.ext ?_ ?_))
    · refine Prod.ext ?_ ?_
      · show x.1 - (lam d₁).1 - (lam d₂).1 = t.2.2.1.1
        have h1 : (lam d₁).1 = t.1.1.1 := congrArg Prod.fst hd₁lam
        have h2 : (lam d₂).1 = t.2.1.1.1 := congrArg Prod.fst hd₂lam
        rw [h1, h2, ← hfst]; abel
      · show x.2 - (lam d₁).2 - (lam d₂).2 = t.2.2.1.2
        have h1 : (lam d₁).2 = t.1.1.2 := congrArg Prod.snd hd₁lam
        have h2 : (lam d₂).2 = t.2.1.1.2 := congrArg Prod.snd hd₂lam
        rw [h1, h2, ← hsnd]; abel
    · ext j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hsumm
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hj ⊢
      omega
  have hDfin : (⋃ s ∈ {d : L | d ∈ C ∧ weight d ≤ (u + T) + (u' + T) ∧
        x.1 - (lam d).1 ∈ E}, {d : L | d ∈ C ∧ e d < e s + 1}).Finite :=
    (hE x.1 _).biUnion (fun s _ => hfin (e s + 1))
  exact Set.Finite.subset
    (((hDfin.prod (fourierFinsupp_le_finite m)).prod
      (hDfin.prod (fourierFinsupp_le_finite m))).image _) hsub

/-- The action of a `lam`-reindexed chamber scalar on a second-target input supported in
`E` exists: at each target only finitely many pairs contribute. -/
theorem fourierChamberFrame_action_exists_lam
    {L J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C E : AddSubmonoid L} {weight : L →+ ℤ} {theta : J → ℤ} {lam : L →+ L × ℤ}
    (hE : ∀ (l : L) (B : ℤ), {d | d ∈ C ∧ weight d ≤ B ∧ l - (lam d).1 ∈ E}.Finite)
    {u : ℤ} {c : L → (J →₀ ℕ) → Polynomial ℂ}
    (hc : FourierChamberScalarWeight (C : Set L) weight theta u c)
    {rc : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    (hrc : FourierCoefficientReindex (fun l : L => lam l) c rc)
    {v : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (hv : ∀ x m, x.1 ∉ E → v x m = 0) :
    ∃ out : (L × ℤ) → (J →₀ ℕ) → Polynomial H,
      FourierChamberScalarAction theta rc v out := by
  classical
  have hc_iff := (fourierChamberScalarWeight_iff (C : Set L) weight theta u c).mp hc
  refine ⟨fun x m => ∑ᶠ p : ((L × ℤ) × (J →₀ ℕ)) × ((L × ℤ) × (J →₀ ℕ)),
    (if p.1.1 + p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
      bulkKoszulSign theta (p.1.2.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
        ((rc p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2)
    else 0), ?_⟩
  refine fourierChamberScalarAction_of_spec theta rc v _ ?_
  intro x m
  refine ⟨?_, ?_⟩
  set T : ℤ := m.sum fun j e => (e : ℤ) * |theta j| with hTdef
  refine Set.Finite.subset (s := (fun q : L × (J →₀ ℕ) => ((lam q.1, q.2), (x - lam q.1, m - q.2))) ''
    ({d : L | d ∈ C ∧ weight d ≤ u + T ∧ x.1 - (lam d).1 ∈ E} ×ˢ
      {m₁ : J →₀ ℕ | m₁ ≤ m})) ?_ ?_
  · exact ((hE x.1 _).prod (fourierFinsupp_le_finite m)).image _
  intro p hp
  rw [Function.mem_support] at hp
  by_cases hcond : p.1.1 + p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧
      (∀ j, Odd (theta j) → m j ≤ 1)
  · rw [if_pos hcond] at hp
    have hmul : (rc p.1.1 p.1.2).map (algebraMap ℂ H) * v p.2.1 p.2.2 ≠ 0 := by
      intro h0
      apply hp
      rw [h0, smul_zero]
    have hrcne : (rc p.1.1 p.1.2).map (algebraMap ℂ H) ≠ 0 :=
      fun h0 => hmul (by rw [h0, zero_mul])
    have hvne : v p.2.1 p.2.2 ≠ 0 := fun h0 => hmul (by rw [h0, mul_zero])
    have hrcne' : rc p.1.1 p.1.2 ≠ 0 := fun h0 => hrcne (by rw [h0, Polynomial.map_zero])
    obtain ⟨d, hdlam, hdne⟩ : ∃ d, lam d = p.1.1 ∧ c d p.1.2 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hrcne' (fourierCoefficientReindex_eq_zero hrc _ _ hcon)
    have hm1le : p.1.2 ≤ m := by
      intro j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hcond.2.1
      simp only [Finsupp.add_apply] at hj
      omega
    have hdC : d ∈ C := by
      by_contra hnot
      exact hdne (hc_iff.1 d p.1.2 (Or.inl hnot))
    have hex : ∃ k, (c d p.1.2).coeff k ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hdne (Polynomial.ext fun k => by simp [hcon k])
    obtain ⟨k, hk⟩ := hex
    have hEq := hc_iff.2 d p.1.2 k hk
    have hle2 : -(p.1.2.sum fun j e => (e : ℤ) * theta j) ≤ T :=
      fourierBulk_neg_sum_le hm1le
    have hdw : weight d ≤ u + T := by
      have hk0 : (0 : ℤ) ≤ 2 * (k : ℤ) := by positivity
      linarith
    have hvE : p.2.1.1 ∈ E := by
      by_contra hnot
      exact hvne (hv _ _ hnot)
    have hfst : p.1.1.1 + p.2.1.1 = x.1 := congrArg Prod.fst hcond.1
    have hsnd : p.1.1.2 + p.2.1.2 = x.2 := congrArg Prod.snd hcond.1
    have hdE : x.1 - (lam d).1 ∈ E := by
      have h1 : (lam d).1 = p.1.1.1 := congrArg Prod.fst hdlam
      have heq : x.1 - (lam d).1 = p.2.1.1 := by
        rw [h1, ← hfst]; abel
      rw [heq]; exact hvE
    refine ⟨(d, p.1.2), ⟨⟨hdC, hdw, hdE⟩, hm1le⟩, ?_⟩
    show ((lam d, p.1.2), (x - lam d, m - p.1.2)) = p
    refine Prod.ext (Prod.ext hdlam rfl) (Prod.ext ?_ ?_)
    · refine Prod.ext ?_ ?_
      · show x.1 - (lam d).1 = p.2.1.1
        have h1 : (lam d).1 = p.1.1.1 := congrArg Prod.fst hdlam
        rw [h1, ← hfst]; abel
      · show x.2 - (lam d).2 = p.2.1.2
        have h1 : (lam d).2 = p.1.1.2 := congrArg Prod.snd hdlam
        rw [h1, ← hsnd]; abel
    · ext j
      have hj := congrArg (fun f : J →₀ ℕ => f j) hcond.2.1
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hj ⊢
      omega
  · rw [if_neg hcond] at hp
    exact absurd hp (by simp)
  · apply finsum_congr
    intro p
    by_cases hcond : p.1.1 + p.2.1 = x ∧ p.1.2 + p.2.2 = m ∧
        (∀ j, Odd (theta j) → m j ≤ 1)
    · rw [if_pos hcond, if_pos hcond]
    · rw [if_neg hcond, if_neg hcond]

end HodgeAtoms
