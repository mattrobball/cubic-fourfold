module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Indicator
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Order.Lex
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Data.PNat.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public noncomputable section

open scoped BigOperators

namespace HodgeAtoms

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "BulkIdx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- The indicator function of a finite set of odd bulk indices, as a finitely supported
exponent function. -/
def chartBulkIndicator {d : Pos → ℕ} (s : Finset (OddIdx[d])) : OddIdx[d] →₀ ℕ :=
  Finsupp.indicator s (fun _ _ => 1)

@[simp] theorem chartBulkIndicator_apply {d : Pos → ℕ} (s : Finset (OddIdx[d]))
    (a : OddIdx[d]) :
    chartBulkIndicator s a = if a ∈ s then 1 else 0 := by
  classical
  simp [chartBulkIndicator, Finsupp.indicator_apply]

/-- The chart bulk monomial carried by a bulk index: the odd coordinates are turned into a
finitely supported exponent function with values zero or one. -/
def chartBulkOfIndex {d : Pos → ℕ} (ν : BulkIdx[d]) : CBulk[d] :=
  (ν.1, chartBulkIndicator ν.2)

/-- The bulk index underlying a chart bulk exponent function, defined through its support; it
agrees with the original function when all odd exponents are at most one. -/
def chartBulkIndexOf {d : Pos → ℕ} (b : CBulk[d]) : BulkIdx[d] :=
  (b.1, b.2.support)

/-- The total exponent function on all positive integer bulk coordinates of a chart bulk
monomial. -/
def chartBulkExponent {d : Pos → ℕ} (b : CBulk[d]) : Pos →₀ ℕ :=
  b.1.mapDomain Subtype.val + b.2.mapDomain Subtype.val

/-- The total exponent function of a chart bulk monomial, reindexed along an equivalence
between the ordered bulk indices and the positive integers. -/
def chartBulkToM {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos) (b : CBulk[d]) :
    Lex (Fin N × ℕ) →₀ ℕ :=
  Finsupp.domCongr e.symm (chartBulkExponent b)

/-- The total exponent function attached to a bulk index. -/
def chartBulkOfIndexToM {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (ν : BulkIdx[d]) : Lex (Fin N × ℕ) →₀ ℕ :=
  chartBulkToM e (chartBulkOfIndex ν)

theorem chartBulkOfIndex_chartBulkIndexOf {d : Pos → ℕ} {b : CBulk[d]}
    (hb : ∀ a, b.2 a ≤ 1) :
    chartBulkOfIndex (chartBulkIndexOf b) = b := by
  classical
  refine Prod.ext rfl ?_
  ext a
  rw [chartBulkOfIndex, chartBulkIndexOf, chartBulkIndicator_apply]
  by_cases ha : a ∈ b.2.support
  · have hne : b.2 a ≠ 0 := Finsupp.mem_support_iff.mp ha
    have hpos : 0 < b.2 a := Nat.pos_of_ne_zero hne
    have hle := hb a
    rw [if_pos ha]
    omega
  · rw [if_neg ha]
    exact (Finsupp.notMem_support_iff.mp ha).symm

theorem chartBulkIndexOf_chartBulkOfIndex {d : Pos → ℕ} (ν : BulkIdx[d]) :
    chartBulkIndexOf (chartBulkOfIndex ν) = ν := by
  classical
  refine Prod.ext rfl ?_
  ext a
  dsimp only [chartBulkOfIndex, chartBulkIndexOf]
  rw [Finsupp.mem_support_iff, chartBulkIndicator_apply]
  by_cases ha : a ∈ ν.2 <;> simp [ha]

theorem chartBulkExponent_apply_of_even {d : Pos → ℕ} (b : CBulk[d]) {a : Pos}
    (ha : Even (d a)) :
    chartBulkExponent b a = b.1 ⟨a, ha⟩ := by
  classical
  unfold chartBulkExponent
  have h1 : (b.1.mapDomain Subtype.val) a = b.1 ⟨a, ha⟩ := by
    have := Finsupp.mapDomain_apply_of_injective (f := (Subtype.val : EvenIdx[d] → Pos))
      Subtype.val_injective b.1 ⟨a, ha⟩
    simpa using this
  have h2 : (b.2.mapDomain Subtype.val) a = 0 := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finsupp.single_apply]
    split_ifs with hxy
    · exfalso
      exact (Nat.not_odd_iff_even.mpr ha) (hxy ▸ x.2)
    · rfl
  rw [Finsupp.add_apply, h1, h2, add_zero]

theorem chartBulkExponent_apply_of_not_even {d : Pos → ℕ} (b : CBulk[d]) {a : Pos}
    (ha : ¬ Even (d a)) :
    chartBulkExponent b a = b.2 ⟨a, Nat.not_even_iff_odd.mp ha⟩ := by
  classical
  unfold chartBulkExponent
  have h1 : (b.1.mapDomain Subtype.val) a = 0 := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finsupp.single_apply]
    split_ifs with hxy
    · exfalso
      exact ha (hxy ▸ x.2)
    · rfl
  have h2 : (b.2.mapDomain Subtype.val) a =
      b.2 ⟨a, Nat.not_even_iff_odd.mp ha⟩ := by
    have := Finsupp.mapDomain_apply_of_injective (f := (Subtype.val : OddIdx[d] → Pos))
      Subtype.val_injective b.2 ⟨a, Nat.not_even_iff_odd.mp ha⟩
    simpa using this
  rw [Finsupp.add_apply, h1, h2, zero_add]

theorem chartBulkToM_apply {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (b : CBulk[d]) (j : Lex (Fin N × ℕ)) :
    chartBulkToM e b j = chartBulkExponent b (e j) := by
  classical
  unfold chartBulkToM
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  simp

theorem chartBulkExponent_add {d : Pos → ℕ} (b b' : CBulk[d]) :
    chartBulkExponent (b + b') = chartBulkExponent b + chartBulkExponent b' := by
  classical
  ext p
  simp only [chartBulkExponent, Prod.fst_add, Prod.snd_add, Finsupp.mapDomain_add,
    Finsupp.add_apply]
  ac_rfl

theorem chartBulkToM_add {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (b b' : CBulk[d]) :
    chartBulkToM e (b + b') = chartBulkToM e b + chartBulkToM e b' := by
  classical
  show Finsupp.domCongr e.symm (chartBulkExponent (b + b')) =
    Finsupp.domCongr e.symm (chartBulkExponent b) +
      Finsupp.domCongr e.symm (chartBulkExponent b')
  rw [chartBulkExponent_add, map_add]

@[simp] theorem chartBulkToM_zero {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos) :
    chartBulkToM (d := d) e 0 = 0 := by
  classical
  simp [chartBulkToM, chartBulkExponent]

theorem chartBulkToM_injective {N : ℕ} {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos) :
    Function.Injective (chartBulkToM (d := d) e) := by
  classical
  intro b b' h
  refine Prod.ext ?_ ?_
  · ext x
    have hval := congrArg (fun m => m (e.symm (x : Pos))) h
    simp only [chartBulkToM_apply, Equiv.apply_symm_apply] at hval
    rw [chartBulkExponent_apply_of_even b x.2,
      chartBulkExponent_apply_of_even b' x.2] at hval
    exact hval
  · ext x
    have hval := congrArg (fun m => m (e.symm (x : Pos))) h
    simp only [chartBulkToM_apply, Equiv.apply_symm_apply] at hval
    rw [chartBulkExponent_apply_of_not_even b (Nat.not_even_iff_odd.mpr x.2),
      chartBulkExponent_apply_of_not_even b' (Nat.not_even_iff_odd.mpr x.2)] at hval
    exact hval

theorem chartBulkOfIndexToM_injective {N : ℕ} {d : Pos → ℕ}
    (e : Lex (Fin N × ℕ) ≃ Pos) :
    Function.Injective (chartBulkOfIndexToM (N := N) (d := d) e) := by
  intro ν ν' h
  have h' : chartBulkToM (d := d) e (chartBulkOfIndex ν) =
      chartBulkToM (d := d) e (chartBulkOfIndex ν') := h
  have heq := chartBulkToM_injective (d := d) e h'
  have := congrArg chartBulkIndexOf heq
  simpa [chartBulkIndexOf_chartBulkOfIndex] using this

theorem chartBulkOfIndexToM_add_of_disjoint {N : ℕ} {d : Pos → ℕ}
    (e : Lex (Fin N × ℕ) ≃ Pos) (ν₁ ν₂ : BulkIdx[d])
    (hd : Disjoint ν₁.2 ν₂.2) :
    chartBulkOfIndexToM e ν₁ + chartBulkOfIndexToM e ν₂ =
      chartBulkOfIndexToM e (ν₁.1 + ν₂.1, ν₁.2 ∪ ν₂.2) := by
  classical
  have hsum : chartBulkOfIndex (ν₁.1 + ν₂.1, ν₁.2 ∪ ν₂.2) =
      chartBulkOfIndex ν₁ + chartBulkOfIndex ν₂ := by
    refine Prod.ext rfl ?_
    ext a
    simp only [chartBulkOfIndex, Prod.snd_add, Pi.add_apply,
      chartBulkIndicator_apply]
    have hno : ¬ (a ∈ ν₁.2 ∧ a ∈ ν₂.2) :=
      fun h => Finset.disjoint_left.mp hd h.1 h.2
    by_cases ha : a ∈ ν₁.2 <;> by_cases hb : a ∈ ν₂.2
    · exact absurd ⟨ha, hb⟩ hno
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp only [chartBulkOfIndexToM, hsum]
  rw [chartBulkToM_add]

theorem chartBulkExponent_ofIndex {d : Pos → ℕ} (ν : BulkIdx[d]) :
    chartBulkExponent (chartBulkOfIndex ν) =
      ν.1.mapDomain Subtype.val +
        ∑ a ∈ ν.2, Finsupp.single a.1 1 := by
  classical
  have hsupp : (chartBulkIndicator ν.2).support = ν.2 := by
    ext a
    by_cases ha : a ∈ ν.2 <;> simp [Finsupp.mem_support_iff, chartBulkIndicator_apply, ha]
  simp only [chartBulkExponent, chartBulkOfIndex]
  congr 1
  ext p
  rw [Finsupp.mapDomain_apply, Finsupp.sum, hsupp]
  have hsumR : (∑ a ∈ ν.2, Finsupp.single (a : Pos) 1) p =
      ∑ a ∈ ν.2, (Finsupp.single (a : Pos) 1) p := by
    change (Finsupp.applyAddHom p) (∑ a ∈ ν.2, Finsupp.single (a : Pos) 1) = _
    rw [map_sum]
    simp [Finsupp.applyAddHom_apply]
  rw [hsumR]
  apply Finset.sum_congr rfl
  intro a ha
  rw [chartBulkIndicator_apply, ite_eq_left ha]

end HodgeAtoms
