module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.twist_hom
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.bulk_finite
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-! ### Abstract data for the center substitution kernel

This file is purely algebraic. The following geometric inputs are treated as abstract data:

* `Lam` an additive group with a submonoid `Eff` of effective classes, a rank `rk : Lam →+ ℤ`
  which is positive on the nonzero effective classes and bounded on the rank-bounded sets,
  and pairwise finiteness of decompositions;
* `ZG` an additive group with a submonoid `DZc` of effective classes (playing the role of the
  effective classes of the center), a rank `RK : ZG →+ ℤ` with the same properties, and
  `push : ZG →+ Lam` with finite fibres on `DZc` landing in `Eff`, and `rd : ZG →+ ℤ`;
* `DW` an additive monoid with `coord : DW →+ Lam`, finite fibres, vanishing kernel and image
  in `Eff`;
* a coefficient family `a b d m` with the properties (4.1)-(4.5) of the input series.

From these we build the signed convolution rings `T0` (over `Lam × (BW →₀ ℕ)`), `T` (over
`(ZG × ℤ) × (B →₀ ℕ)`, the source) and `T'` (over `(Lam × ℤ) × (BW →₀ ℕ)`, the target), the
bound on the Laurent support, the input family `alpha` and the substitution kernel.
-/

universe u

section Cone

variable {Lam : Type u} [AddCommGroup Lam] {BW : Type u} [LinearOrder BW]
  {Eff : AddSubmonoid Lam} {rk : Lam →+ ℤ}

/-- The rank on exponents of the family ring on the first factor: an additive rank of the
class group plus the degree of the monomial. -/
def familyExponentRank (rk : Lam →+ ℤ) : (Lam × (BW →₀ ℕ)) →+ ℤ where
  toFun p := rk p.1 + (p.2.degree : ℤ)
  map_zero' := by simp
  map_add' p q := by
    show rk (p.1 + q.1) + (((p.2 + q.2).degree : ℕ) : ℤ) =
      rk p.1 + (p.2.degree : ℤ) + (rk q.1 + (q.2.degree : ℤ))
    rw [map_add, map_add]
    push_cast
    ring

theorem familyExponentRank_apply (p : Lam × (BW →₀ ℕ)) :
    familyExponentRank rk p = rk p.1 + (p.2.degree : ℤ) := by
  rfl

/-- The submonoid of exponents with effective class and arbitrary monomial. -/
def effMonomialCone (Eff : AddSubmonoid Lam) : AddSubmonoid (Lam × (BW →₀ ℕ)) where
  carrier := {p | p.1 ∈ Eff}
  zero_mem' := Eff.zero_mem
  add_mem' := by
    rintro a b h₁ h₂
    exact Eff.add_mem h₁ h₂

theorem mem_effMonomialCone {p : Lam × (BW →₀ ℕ)} :
    p ∈ effMonomialCone Eff ↔ p.1 ∈ Eff := by
  rfl

/-- The rank of an effective exponent is nonnegative. -/
theorem familyExponentRank_nonneg (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    {y : Lam × (BW →₀ ℕ)} (hy : y ∈ effMonomialCone Eff) :
    0 ≤ familyExponentRank rk y := by
  have h1 : y.1 ∈ Eff := hy
  by_cases h : y.1 = 0
  · rw [familyExponentRank_apply, h, map_zero]
    exact Int.natCast_nonneg _
  · exact le_trans (hrk y.1 h1 h).le (le_add_of_nonneg_right (Int.natCast_nonneg _))

/-- The rank of a nonzero effective exponent is positive. -/
theorem familyExponentRank_pos (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    {y : Lam × (BW →₀ ℕ)} (hy : y ∈ effMonomialCone Eff) (hy0 : y ≠ 0) :
    0 < familyExponentRank rk y := by
  have h1 : y.1 ∈ Eff := hy
  by_cases h : y.1 = 0
  · have h3 : y.2 ≠ 0 := by
      intro h4
      exact hy0 (Prod.ext h h4)
    have h4 : 0 < y.2.degree := by
      by_contra h5
      push_neg at h5
      exact h3 ((Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h5))
    rw [familyExponentRank_apply, h, map_zero]
    omega
  · have h5 : 0 < rk y.1 := hrk y.1 h1 h
    rw [familyExponentRank_apply]
    omega

/-- The length of a list of nonzero effective exponents is bounded by the sum of their ranks. -/
theorem list_familyExponentRank_length_le (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (fs : List (Lam × (BW →₀ ℕ)))
    (hfs : ∀ y ∈ fs, y ∈ effMonomialCone Eff ∧ y ≠ 0) :
    (fs.length : ℤ) ≤ (fs.map fun y => familyExponentRank rk y).sum := by
  induction fs with
  | nil => simp
  | cons y ys ih =>
    have hy := hfs y List.mem_cons_self
    have h1 := ih fun z hz => hfs z (List.mem_cons_of_mem y hz)
    have h2 := familyExponentRank_pos hrk hy.1 hy.2
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    omega

/-- Pairwise decompositions into effective exponents are finite. -/
theorem effMonomialCone_pairwise_finite (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite) (x : Lam × (BW →₀ ℕ)) :
    {y | y ∈ effMonomialCone Eff ∧ ∃ y' ∈ effMonomialCone Eff, y + y' = x}.Finite := by
  have h1 : Set.Finite {y : Lam × (BW →₀ ℕ) | y.1 ∈ Eff ∧ rk y.1 ≤ rk x.1 ∧ y.2 ≤ x.2} := by
    have hprod := (hEffTop (rk x.1)).prod (finsupp_le_finite_heat x.2)
    refine hprod.subset ?_
    rintro y ⟨hy1, hy2, hy3⟩
    exact ⟨⟨hy1, hy2⟩, hy3⟩
  refine Set.Finite.subset h1 ?_
  rintro y ⟨hy, y', hy', hxy⟩
  have e1 : y.1 + y'.1 = x.1 := congrArg Prod.fst hxy
  have e2 : y.2 + y'.2 = x.2 := congrArg Prod.snd hxy
  have hy1 : y.1 ∈ Eff := hy
  have hy1' : rk y'.1 ≥ 0 := by
    by_cases h : y'.1 = 0
    · rw [h, map_zero]
    · exact (hrk y'.1 hy' h).le
  have hbound : rk y.1 ≤ rk x.1 := by
    rw [← e1, map_add]
    omega
  refine ⟨hy1, hbound, fun j => ?_⟩
  rw [← e2, Finsupp.add_apply]
  exact Nat.le_add_right _ _

/-- Finite decompositions of effective exponents into nonzero effective exponents. -/
theorem effMonomialCone_finite_lists (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite) (x : Lam × (BW →₀ ℕ))
    (hx : x.1 ∈ Eff) :
    {fs : List (Lam × (BW →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  refine finite_decompositions (effMonomialCone Eff) (familyExponentRank rk) ?_ ?_ x
    (mem_effMonomialCone.mpr hx)
  · intro y hy hy0
    exact familyExponentRank_pos hrk hy hy0
  · intro x _
    exact effMonomialCone_pairwise_finite hrk hEffTop x

/-- The decomposition lists of an element of the effective-exponent cone are finite:
when `p` is effective this is `effMonomialCone_finite_lists`; otherwise no decomposition
exists, since a sum of effective exponents is effective. -/
theorem decompositionLists_finite (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite) (p : Lam × (BW →₀ ℕ)) :
    {fs : List (Lam × (BW →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone Eff ∧ y ≠ 0) ∧ fs.sum = p}.Finite := by
  by_cases h : p ∈ effMonomialCone Eff
  · exact effMonomialCone_finite_lists hrk hEffTop p h
  · have hempty : {fs : List (Lam × (BW →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ effMonomialCone Eff ∧ y ≠ 0) ∧ fs.sum = p} = ∅ := by
      ext fs
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hfs, hsum⟩
      apply h
      rw [← hsum]
      exact (effMonomialCone Eff).list_sum_mem (fun y hy => (hfs y hy).1)
    rw [hempty]
    exact Set.finite_empty

/-- The decomposition lists of an element of the effective-exponent cone: the list of
nonzero decompositions of `p` into effective exponents. -/
noncomputable def decompositionLists (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite) (p : Lam × (BW →₀ ℕ)) :
    Finset (List (Lam × (BW →₀ ℕ))) :=
  (decompositionLists_finite hrk hEffTop p).toFinset

theorem mem_decompositionLists {hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y}
    {hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite} {p : Lam × (BW →₀ ℕ)}
    {fs : List (Lam × (BW →₀ ℕ))} :
    fs ∈ decompositionLists hrk hEffTop p ↔
      (∀ y ∈ fs, y ∈ effMonomialCone Eff ∧ y ≠ 0) ∧ fs.sum = p :=
  Set.Finite.mem_toFinset _

theorem decompositionLists_nonempty (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite) {p : Lam × (BW →₀ ℕ)}
    (hp : p ∈ effMonomialCone Eff) :
    (decompositionLists hrk hEffTop p).Nonempty := by
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨[], ?_⟩
    rw [mem_decompositionLists]
    exact ⟨by intro y hy; simp at hy, by simp⟩
  · refine ⟨[p], ?_⟩
    rw [mem_decompositionLists]
    refine ⟨fun y hy => ?_, by simp⟩
    have hy' : y = p := List.mem_singleton.mp hy
    subst hy'
    exact ⟨hp, hp0⟩

/-- The sum of effective exponents is effective. -/
theorem sum_mem_effMonomialCone {l : List (Lam × (BW →₀ ℕ))}
    (h : ∀ y ∈ l, y ∈ effMonomialCone Eff) : l.sum ∈ effMonomialCone Eff :=
  (effMonomialCone Eff).list_sum_mem h

theorem effMonomialCone_mem_pairwise_of_mem_sum (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (lp : List (Lam × (BW →₀ ℕ)))
    (h : ∀ y ∈ lp, y ∈ effMonomialCone Eff) {p : Lam × (BW →₀ ℕ)} (hp : p ∈ lp) :
    p ∈ effMonomialCone Eff ∧
      ∃ p' ∈ effMonomialCone Eff, p + p' = lp.sum := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hp
  have hpcone : p ∈ effMonomialCone Eff := by
    apply h p
    simp only [List.mem_append, List.mem_cons]
    simp
  have hmem : ∀ z ∈ l1 ++ l2, z ∈ effMonomialCone Eff := by
    intro z hz
    apply h z
    simp only [List.mem_append, List.mem_cons] at hz ⊢
    rcases hz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  refine ⟨hpcone, (l1 ++ l2).sum, sum_mem_effMonomialCone hmem, ?_⟩
  rw [List.sum_append, List.sum_append, List.sum_cons]
  ac_rfl

theorem list_familyExponentRank_map_sum (l' : List (Lam × (BW →₀ ℕ))) :
    (l'.map fun y => familyExponentRank rk y).sum = familyExponentRank rk l'.sum := by
  induction l' with
  | nil => simp
  | cons y ys ih => rw [List.map_cons, List.sum_cons, List.sum_cons, map_add, ih]

end Cone

/-! ### The source cone

The source of the substitution kernel is the cone of exponents `((dZ, x), e)` with `dZ` an
effective class in `ZG`, an extra power `x ≥ 0` of the Novikov variable, and a bulk monomial `e`.
-/

section NDCone

variable {Lam : Type u} [AddCommGroup Lam] {BW : Type u} [LinearOrder BW]
  {Eff : AddSubmonoid Lam} {ZG : Type u} [AddCommGroup ZG] {B : Type u} [LinearOrder B]
  {DZc : AddSubmonoid ZG} {RK : ZG →+ ℤ}

/-- The rank on the source cone: an ample degree on the effective classes of `ZG` plus the
extra power plus the degree of the monomial. -/
def ndConeRank : ((ZG × ℤ) × (B →₀ ℕ)) →+ ℤ where
  toFun p := RK p.1.1 + p.1.2 + (p.2.degree : ℤ)
  map_zero' := by simp
  map_add' p q := by
    show RK (p.1.1 + q.1.1) + ((p.1.2 + q.1.2 : ℤ)) + (((p.2 + q.2).degree : ℕ) : ℤ) =
      RK p.1.1 + p.1.2 + (p.2.degree : ℤ) + (RK q.1.1 + q.1.2 + (q.2.degree : ℤ))
    rw [map_add, map_add]
    push_cast
    ring

theorem ndConeRank_apply (p : (ZG × ℤ) × (B →₀ ℕ)) :
    ndConeRank (RK := RK) p = RK p.1.1 + p.1.2 + (p.2.degree : ℤ) := by
  rfl

/-- The cone of source exponents: an effective class, a nonnegative power, an arbitrary monomial. -/
def ndCone : AddSubmonoid ((ZG × ℤ) × (B →₀ ℕ)) where
  carrier := {p | p.1.1 ∈ DZc ∧ 0 ≤ p.1.2}
  zero_mem' := ⟨DZc.zero_mem, le_refl 0⟩
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨DZc.add_mem h1 h3, ?_⟩
    show (0 : ℤ) ≤ a.1.2 + b.1.2
    omega

theorem mem_ndCone {p : (ZG × ℤ) × (B →₀ ℕ)} :
    p ∈ ndCone (DZc := DZc) ↔ p.1.1 ∈ DZc ∧ 0 ≤ p.1.2 := by
  rfl

/-- Pairwise decompositions in the source cone are finite. -/
theorem ndCone_pairwise_finite (hrk : ∀ y ∈ DZc, y ≠ 0 → 0 < RK y)
    (hDZTop : ∀ n : ℤ, {g ∈ DZc | RK g ≤ n}.Finite) (x : (ZG × ℤ) × (B →₀ ℕ)) :
    {y | y ∈ ndCone (DZc := DZc) ∧ ∃ y' ∈ ndCone (DZc := DZc), y + y' = x}.Finite := by
  have h1 : Set.Finite {y : (ZG × ℤ) × (B →₀ ℕ) |
      y.1.1 ∈ DZc ∧ RK y.1.1 ≤ RK x.1.1 ∧ 0 ≤ y.1.2 ∧ y.1.2 ≤ x.1.2 ∧ y.2 ≤ x.2} := by
    have hprod := ((hDZTop (RK x.1.1)).prod (Set.finite_Icc 0 x.1.2)).prod
      (finsupp_le_finite_heat x.2)
    refine hprod.subset ?_
    rintro y ⟨hy1, hy2, hy3, hy4, hy5⟩
    exact ⟨⟨⟨hy1, hy2⟩, hy3, hy4⟩, hy5⟩
  refine Set.Finite.subset h1 ?_
  rintro y ⟨hy, y', hy', hxy⟩
  have e1 : y.1.1 + y'.1.1 = x.1.1 := congrArg Prod.fst (congrArg Prod.fst hxy)
  have e2 : y.1.2 + y'.1.2 = x.1.2 := congrArg Prod.snd (congrArg Prod.fst hxy)
  have e3 : y.2 + y'.2 = x.2 := congrArg Prod.snd hxy
  have hy1 : y.1.1 ∈ DZc := hy.1
  have hy1' : RK y'.1.1 ≥ 0 := by
    by_cases h : y'.1.1 = 0
    · rw [h, map_zero]
    · exact (hrk y'.1.1 hy'.1 h).le
  have hy2 : 0 ≤ y.1.2 := hy.2
  have hy2' : 0 ≤ y'.1.2 := hy'.2
  have hbound : RK y.1.1 ≤ RK x.1.1 := by
    rw [← e1, map_add]
    omega
  have hle2 : y.1.2 ≤ x.1.2 := by omega
  refine ⟨hy1, hbound, hy2, hle2, fun j => ?_⟩
  rw [← e3, Finsupp.add_apply]
  exact Nat.le_add_right _ _

/-- Finite decompositions in the source cone. -/
theorem ndCone_finite_lists (hrk : ∀ y ∈ DZc, y ≠ 0 → 0 < RK y)
    (hDZTop : ∀ n : ℤ, {g ∈ DZc | RK g ≤ n}.Finite) (x : (ZG × ℤ) × (B →₀ ℕ))
    (hx : x ∈ ndCone (DZc := DZc)) :
    {fs : List ((ZG × ℤ) × (B →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ ndCone (DZc := DZc) ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  refine finite_decompositions (ndCone (DZc := DZc)) (ndConeRank (RK := RK)) ?_ ?_ x hx
  · intro y hy hy0
    have h1 : y.1.1 ∈ DZc := hy.1
    have h2 : (0 : ℤ) ≤ y.1.2 := hy.2
    have h3 : (0 : ℤ) ≤ (y.2.degree : ℤ) := Int.natCast_nonneg _
    by_cases h : y.1.1 = 0
    · by_cases h4 : y.1.2 = 0
      · have h5 : y.2 ≠ 0 := by
          intro h6
          exact hy0 (Prod.ext (Prod.ext h h4) h6)
        have h6 : 0 < y.2.degree := by
          by_contra h7
          push_neg at h7
          exact h5 ((Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h7))
        rw [ndConeRank_apply, h, h4, map_zero]
        omega
      · have h6 : y.1.2 > 0 := lt_of_le_of_ne h2 (Ne.symm h4)
        rw [ndConeRank_apply, h, map_zero]
        omega
    · have h5 : 0 < RK y.1.1 := hrk y.1.1 h1 h
      rw [ndConeRank_apply]
      omega
  · intro x _
    exact ndCone_pairwise_finite hrk hDZTop x

end NDCone

/-! ### List helper lemmas -/

theorem List.sum_filter_add_sum_filter_not {M : Type*} [AddCommMonoid M]
    (p : M → Prop) [DecidablePred p] (l : List M) :
    (l.filter p).sum + (l.filter (fun a => ¬ p a)).sum = l.sum := by
  simpa using List.sum_map_filter_add_sum_map_filter_not p (id : M → M) l

theorem finite_lists_bounded {α : Type*} (S : Set α) (hS : S.Finite) :
    ∀ n : ℕ, {l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ S}.Finite := by
  intro n
  induction n with
  | zero =>
    have hsub : {l : List α | l.length ≤ 0 ∧ ∀ x ∈ l, x ∈ S} ⊆ {([] : List α)} := by
      intro l hl
      cases l with
      | nil => simp
      | cons x xs => simp at hl
    exact (Set.finite_singleton []).subset hsub
  | succ n ih =>
    have hprod : (S ×ˢ {l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ S}).Finite :=
      hS.prod ih
    have himg : ((fun p : α × List α => p.1 :: p.2) ''
        (S ×ˢ {l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ S})).Finite :=
      hprod.image _
    have htot : ({[]} ∪ (fun p : α × List α => p.1 :: p.2) ''
        (S ×ˢ {l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ S})).Finite :=
      (Set.finite_singleton []).union himg
    refine htot.subset ?_
    intro l hl
    cases l with
    | nil => simp
    | cons x xs =>
      refine Or.inr ⟨(x, xs), ?_, rfl⟩
      constructor
      · exact hl.2 x List.mem_cons_self
      · constructor
        · have hlen : xs.length ≤ n := by
            have h := hl.1
            simpa only [List.length_cons, Nat.succ_le_succ_iff] using h
          exact hlen
        · intro y hy
          exact hl.2 y (List.mem_cons_of_mem x hy)

theorem List.length_le_sum_one_le {l : List ℤ} (h : ∀ x ∈ l, 1 ≤ x) :
    (l.length : ℤ) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons]
    have h1 : (1 : ℤ) ≤ x := h x List.mem_cons_self
    have h2 : (xs.length : ℤ) ≤ xs.sum := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    push_cast
    omega

theorem List.length_filter_add_length_filter_not {α : Type*} (p : α → Prop)
    [DecidablePred p] (l : List α) :
    (l.filter p).length + (l.filter (fun a => ¬ p a)).length = l.length := by
  have h := List.sum_map_filter_add_sum_map_filter_not p (fun _ : α => (1 : ℕ)) l
  simpa using h

theorem List.neg_length_mul_le_sum {l : List ℤ} {B : ℤ} (h : ∀ x ∈ l, -B ≤ x) :
    -((l.length : ℤ) * B) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.sum_cons]
    have hx : -B ≤ x := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hsplit : -(((xs.length + 1 : ℕ) : ℤ) * B) =
        -(((xs.length : ℕ) : ℤ) * B) - B := by
      push_cast
      ring
    rw [hsplit]
    linarith

theorem List.forall_le_sum_add_length_mul {l : List ℤ} {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ x ∈ l, -B ≤ x) {y : ℤ} (hy : y ∈ l) :
    y ≤ l.sum + (l.length : ℤ) * B := by
  induction l with
  | nil => simp at hy
  | cons x xs ih =>
    have hx : -B ≤ x := h x List.mem_cons_self
    have hxs : ∀ z ∈ xs, -B ≤ z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hlow := List.neg_length_mul_le_sum hxs
    rcases List.mem_cons.mp hy with rfl | hyxs
    · rw [List.sum_cons, List.length_cons]
      push_cast
      have hnonneg : 0 ≤ xs.sum + (xs.length : ℤ) * B + B := by linarith
      linarith
    · have ih' := ih hxs hyxs
      rw [List.sum_cons, List.length_cons]
      push_cast
      have hxB : 0 ≤ x + B := by linarith
      linarith

theorem neg_one_pow_bulkCrossExp_swap {J : Type*} [LinearOrder J] (θ : J → ℤ)
    (p q : J →₀ ℕ) (hgood : ∀ j, Odd (θ j) → (p + q) j ≤ 1) {d₁ d₂ : ℤ}
    (h₁ : Odd d₁ ↔ Odd (bulkOddExp θ p))
    (h₂ : Odd d₂ ↔ Odd (bulkOddExp θ q)) :
    (-1 : ℂ) ^ bulkCrossExp θ p q =
      (if Odd d₁ ∧ Odd d₂ then (-1 : ℂ) else 1) *
        (-1 : ℂ) ^ bulkCrossExp θ q p := by
  have hdiag : (p.sum fun j n => if Odd (θ j) then n * q j else 0) = 0 := by
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hjodd : Odd (θ j)
    · rw [if_pos hjodd]
      have hle := hgood j hjodd
      rw [Finsupp.add_apply] at hle
      have hz : p j * q j = 0 := by
        by_cases hpj : p j = 0
        · rw [hpj, zero_mul]
        · have hqj : q j = 0 := by omega
          rw [hqj, mul_zero]
      exact hz
    · rw [if_neg hjodd]
  have hcast := bulkCrossExp_cast_add θ p q
  rw [hdiag] at hcast
  simp at hcast
  have hd1 : ((bulkOddExp θ p : ℕ) : ZMod 2) =
      if Odd d₁ then (1 : ZMod 2) else 0 := by
    by_cases h : Odd d₁
    · rw [if_pos h]
      exact ZMod.natCast_eq_one_iff_odd.mpr (h₁.mp h)
    · rw [if_neg h]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1)
        ((bulkOddExp θ p : ℕ) : ZMod 2) with hp0 | hp1
      · exact hp0
      · exact absurd (h₁.mpr (ZMod.natCast_eq_one_iff_odd.mp hp1)) h
  have hd2 : ((bulkOddExp θ q : ℕ) : ZMod 2) =
      if Odd d₂ then (1 : ZMod 2) else 0 := by
    by_cases h : Odd d₂
    · rw [if_pos h]
      exact ZMod.natCast_eq_one_iff_odd.mpr (h₂.mp h)
    · rw [if_neg h]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1)
        ((bulkOddExp θ q : ℕ) : ZMod 2) with hp0 | hp1
      · exact hp0
      · exact absurd (h₂.mpr (ZMod.natCast_eq_one_iff_odd.mp hp1)) h
  have hprod : ((bulkOddExp θ p : ℕ) : ZMod 2) * ((bulkOddExp θ q : ℕ) : ZMod 2) =
      if Odd d₁ ∧ Odd d₂ then (1 : ZMod 2) else 0 := by
    rw [hd1, hd2]
    by_cases h1 : Odd d₁ <;> by_cases h2 : Odd d₂ <;> simp [h1, h2]
  rw [hprod] at hcast
  have hsumcast : (((bulkCrossExp θ p q + bulkCrossExp θ q p : ℕ) : ZMod 2)) =
      if Odd d₁ ∧ Odd d₂ then (1 : ZMod 2) else 0 := by
    rw [Nat.cast_add]
    exact hcast
  have hAB : (-1 : ℂ) ^ (bulkCrossExp θ p q + bulkCrossExp θ q p) =
      (if Odd d₁ ∧ Odd d₂ then (-1 : ℂ) else 1) := by
    by_cases hboth : Odd d₁ ∧ Odd d₂
    · rw [if_pos hboth] at hsumcast ⊢
      exact Odd.neg_one_pow (ZMod.natCast_eq_one_iff_odd.mp hsumcast)
    · rw [if_neg hboth] at hsumcast ⊢
      have hnot : ¬ Odd (bulkCrossExp θ p q + bulkCrossExp θ q p) := by
        intro ho
        have hc := ZMod.natCast_eq_one_iff_odd.mpr ho
        rw [hc] at hsumcast
        exact absurd hsumcast (by decide : (1 : ZMod 2) ≠ 0)
      exact Even.neg_one_pow (Nat.not_odd_iff_even.mp hnot)
  have hB2 : ((-1 : ℂ) ^ bulkCrossExp θ q p) *
      ((-1 : ℂ) ^ bulkCrossExp θ q p) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨bulkCrossExp θ q p, rfl⟩
  have hmul : (-1 : ℂ) ^ bulkCrossExp θ p q *
      (-1 : ℂ) ^ bulkCrossExp θ q p =
      ((if Odd d₁ ∧ Odd d₂ then (-1 : ℂ) else 1) *
        (-1 : ℂ) ^ bulkCrossExp θ q p) * (-1 : ℂ) ^ bulkCrossExp θ q p := by
    rw [← pow_add, hAB]
    rw [mul_assoc, hB2, mul_one]
  exact mul_right_cancel₀
    (pow_ne_zero (bulkCrossExp θ q p) (by norm_num : (-1 : ℂ) ≠ 0)) hmul

theorem sum_toMultiset_map_int {α : Type*} (e : α →₀ ℕ) (g : α → ℤ) :
    ((Finsupp.toMultiset e).map g).sum = e.sum (fun a n => (n : ℤ) * g a) := by
  classical
  induction e using Finsupp.induction with
  | zero => simp
  | single_add a n f ha hfa ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih]
    rw [Finsupp.sum_add_index' (by intro x; simp) (by intro x m1 m2; simp [add_mul])]
    congr 1
    rw [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul]
    simp

theorem sum_map_of_toMultiset_eq_int {α : Type*} (l : List α) (e : α →₀ ℕ) (g : α → ℤ)
    (h : ((l : Multiset α)) = Finsupp.toMultiset e) :
    (l.map g).sum = e.sum (fun a n => (n : ℤ) * g a) := by
  calc
    (l.map g).sum = ((l.map g : List ℤ) : Multiset ℤ).sum := by simp
    _ = ((l : Multiset α).map g).sum := by simp
    _ = ((Finsupp.toMultiset e).map g).sum := by rw [h]
    _ = e.sum (fun a n => (n : ℤ) * g a) := sum_toMultiset_map_int e g

theorem List.eq_zero_of_mem_of_sum_eq_zero {l : List ℤ}
    (hnonneg : ∀ x ∈ l, 0 ≤ x) (hsum : l.sum = 0) : ∀ x ∈ l, x = 0 := by
  revert hnonneg hsum
  induction l with
  | nil => intro _ _ x hx; simp at hx
  | cons a t ih =>
    intro hnonneg hsum x hx
    have ha : 0 ≤ a := hnonneg a List.mem_cons_self
    have ht_nonneg : ∀ y ∈ t, 0 ≤ y := fun y hy => hnonneg y (List.mem_cons_of_mem _ hy)
    have ht_sum_nonneg : 0 ≤ t.sum := List.sum_nonneg ht_nonneg
    have hsum' : a + t.sum = 0 := by simpa using hsum
    have ha0 : a = 0 := by omega
    have ht0 : t.sum = 0 := by omega
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha0
    · exact ih ht_nonneg ht0 x hxt

theorem List.sum_map_le_add_sum_map {α : Type*} {l : List α} {f g : α → ℤ}
    (h : ∀ x ∈ l, f x ≤ g x) (hg : ∀ x ∈ l, 0 ≤ g x) {x : α} (hx : x ∈ l) :
    (l.map f).sum ≤ f x + (l.map g).sum := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    have ha : f a ≤ g a := h a List.mem_cons_self
    have hga : 0 ≤ g a := hg a List.mem_cons_self
    have ht_le : ∀ y ∈ t, f y ≤ g y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ht_nonneg : ∀ y ∈ t, 0 ≤ g y := fun y hy => hg y (List.mem_cons_of_mem _ hy)
    have hsum_t_ft : (t.map f).sum ≤ (t.map g).sum :=
      List.sum_le_sum (l := t) (f := f) (g := g) ht_le
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [List.map_cons, List.sum_cons]
      rw [List.map_cons, List.sum_cons]
      linarith
    · have ih' := ih ht_le ht_nonneg hxt
      rw [List.map_cons, List.sum_cons]
      rw [List.map_cons, List.sum_cons]
      linarith

theorem List.sum_map_cast_int {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map fun x => (f x : ℤ)).sum = ((l.map f).sum : ℕ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]

/-! ### The Laurent-support bound -/

section Bound

variable {Lam : Type u} [AddCommGroup Lam] {BW : Type u} [LinearOrder BW]
  {Eff : AddSubmonoid Lam} {rk : Lam →+ ℤ}
  {ZG : Type u} [AddCommGroup ZG] {B : Type u} [LinearOrder B]
  {DZc : AddSubmonoid ZG} {DW : Type u} [AddCommMonoid DW]
  {coord : DW →+ Lam} {a : B → DW → (BW →₀ ℕ) → ℂ} {kOf : B → ℤ}
  {push : ZG →+ Lam} {rd : ZG →+ ℤ}

/-- The constants from the Laurent support hypothesis, maximised over the finite fibre of the
coordinate map. -/
noncomputable def fiberBound (hk : ∀ (d : DW) (m : BW →₀ ℕ),
    ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite) (l : Lam) (m : BW →₀ ℕ) : ℕ :=
  (hfincoord l).toFinset.sup fun d => Classical.choose (hk d m)

theorem fiberBound_spec (hk : ∀ (d : DW) (m : BW →₀ ℕ),
    ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite) (l : Lam) (m : BW →₀ ℕ)
    (d : DW) (hd : coord d = l) (b : B) (hab : a b d m ≠ 0) :
    (kOf b : ℤ) ≤ (fiberBound (a := a) (kOf := kOf) hk hfincoord l m : ℤ) := by
  have h1 := (hk d m).choose_spec b hab
  have h2 : Classical.choose (hk d m) ≤ fiberBound (a := a) (kOf := kOf) hk hfincoord l m :=
    Finset.le_sup (f := fun d => Classical.choose (hk d m))
      ((Set.Finite.mem_toFinset (hfincoord l)).mpr hd)
  refine le_trans h1 ?_
  exact_mod_cast h2

/-- The contribution of the Laurent lower bound `-rd` of the center effective classes. -/
noncomputable def rdFiberBound
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite) (l : Lam) : ℕ :=
  (hfinpush l).toFinset.sup fun y => (-(rd y)).toNat

theorem rd_le_rdFiberBound
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite) {l : Lam} {y : ZG}
    (hy : y ∈ DZc) (hp : push y = l) :
    -(rd y) ≤ (rdFiberBound (rd := rd) hfinpush l : ℤ) := by
  have hmem : y ∈ (hfinpush l).toFinset :=
    (Set.Finite.mem_toFinset (hfinpush l)).mpr ⟨hy, hp⟩
  have hle : ((-(rd y)).toNat : ℕ) ≤ rdFiberBound (rd := rd) hfinpush l :=
    Finset.le_sup (f := fun y : ZG => (-(rd y)).toNat) hmem
  have h1 : -(rd y) ≤ ((-(rd y)).toNat : ℤ) := by
    by_cases h : 0 ≤ -(rd y)
    · rw [Int.toNat_of_nonneg h]
    · have hnonneg : (0 : ℤ) ≤ ((-(rd y)).toNat : ℤ) := Int.natCast_nonneg _
      omega
  exact le_trans h1 (by exact_mod_cast hle)

/-- The bound attached to a single effective exponent: the maximum of the Laurent support
bound from the input coefficients and of the center Laurent bound `-rd`. -/
noncomputable def boundBase (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite)
    (p : Lam × (BW →₀ ℕ)) : ℕ :=
  max (fiberBound (a := a) (kOf := kOf) hk hfincoord p.1 p.2)
    (rdFiberBound (rd := rd) hfinpush p.1)

/-- The bound on the powers of the equivariant parameter in the coefficients of the input
series: the supremum, over the decompositions of the exponent, of the sum of the base bounds. -/
noncomputable def bound (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite)
    (p : Lam × (BW →₀ ℕ)) : ℕ :=
  (decompositionLists hrk hEffTop p).sup fun fs =>
    (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd)
      hrk hEffTop hk hfincoord hfinpush y).sum

/-- Concatenating lists of decompositions shows superadditivity of the bound. -/
theorem bound_superadditive (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite)
    {p q : Lam × (BW →₀ ℕ)} (hp : p ∈ effMonomialCone Eff) (hq : q ∈ effMonomialCone Eff) :
    bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p +
        bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush q ≤
      bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q) := by
  have key : ∀ fs ∈ decompositionLists hrk hEffTop (p := p),
      (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum +
        bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush q ≤
      bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q) := by
    intro fs hfsp
    have h1 : ∀ gs ∈ decompositionLists hrk hEffTop (p := q),
        (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum +
          (gs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum ≤
          bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q) := by
      intro gs hgsq
      have hmem : fs ++ gs ∈ decompositionLists hrk hEffTop (p := p + q) := by
        rw [mem_decompositionLists]
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases List.mem_append.mp hy with h | h
          · exact (mem_decompositionLists.mp hfsp).1 y h
          · exact (mem_decompositionLists.mp hgsq).1 y h
        · rw [List.sum_append, (mem_decompositionLists.mp hfsp).2,
            (mem_decompositionLists.mp hgsq).2]
      have hle := Finset.le_sup (f := fun gs' : List (Lam × (BW →₀ ℕ)) =>
          (gs'.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum) hmem
      rw [List.map_append, List.sum_append] at hle
      exact hle
    obtain ⟨g0, hg0⟩ := decompositionLists_nonempty hrk hEffTop hq
    have hfg : (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum ≤
        bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q) := by
      have h := h1 g0 hg0
      omega
    have h4 : (decompositionLists hrk hEffTop (p := q)).sup
        (fun gs : List (Lam × (BW →₀ ℕ)) =>
          (gs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum) ≤
        bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q) -
          (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum :=
      Finset.sup_le fun gs hgs => by have h := h1 gs hgs; omega
    have h5 : (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum +
        (decompositionLists hrk hEffTop (p := q)).sup
          (fun gs : List (Lam × (BW →₀ ℕ)) =>
            (gs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum) ≤
        bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q) := by
      omega
    exact h5
  obtain ⟨fs₀, hfs₀⟩ := decompositionLists_nonempty hrk hEffTop hp
  have hQ : bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush q ≤ bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q) := by
    have h := key fs₀ hfs₀
    omega
  have h6 : (decompositionLists hrk hEffTop (p := p)).sup
      (fun fs : List (Lam × (BW →₀ ℕ)) =>
        (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum) ≤
      bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q) - bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush q :=
    Finset.sup_le fun fs hfsp => by have h := key fs hfsp; omega
  show (decompositionLists hrk hEffTop (p := p)).sup
      (fun fs : List (Lam × (BW →₀ ℕ)) =>
        (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum) +
      bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush q ≤ bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (p + q)
  omega


/-- Only the empty decomposition of the zero exponent exists, and its bound is zero. -/
theorem bound_zero (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite) :
    bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush 0 = 0 := by
  have hne : decompositionLists hrk hEffTop (p := (0 : Lam × (BW →₀ ℕ))) =
      ({([] : List (Lam × (BW →₀ ℕ)))} : Finset _) := by
    ext fs
    rw [mem_decompositionLists, Finset.mem_singleton]
    constructor
    · rintro ⟨hfs, hsum⟩
      have h1 : (fs.length : ℤ) ≤ (fs.map fun y => familyExponentRank rk y).sum :=
        list_familyExponentRank_length_le hrk fs hfs
      have h2 : (fs.map fun y => familyExponentRank rk y).sum = 0 := by
        rw [list_familyExponentRank_map_sum, hsum, map_zero]
      exact List.eq_nil_of_length_eq_zero (by omega)
    · rintro rfl
      exact ⟨by simp, by simp⟩
  rw [bound, hne, Finset.sup_singleton]
  rfl


/-- The sum of bounds over a list of effective decompositions is at most the bound of the sum. -/
theorem bound_list_le (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite)
    (l' : List (Lam × (BW →₀ ℕ))) (h : ∀ y ∈ l', y ∈ effMonomialCone Eff) :
    (l'.map fun y => bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush y).sum ≤
      bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush l'.sum := by
  induction l' with
  | nil => rw [List.map_nil, List.sum_nil, List.sum_nil, bound_zero hrk hEffTop hk hfincoord hfinpush]
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    exact le_trans (Nat.add_le_add_left (ih fun z hz => h z (List.mem_cons_of_mem _ hz)) _)
      (bound_superadditive (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush (h y List.mem_cons_self)
        (sum_mem_effMonomialCone fun z hz => h z (List.mem_cons_of_mem _ hz)))


/-- The bound of a single part is at most the bound of the total of a list of effective
decompositions. -/
theorem bound_le_of_mem {hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y}
    {hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite}
    {hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ)}
    {hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite}
    {hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite}
    {l' : List (Lam × (BW →₀ ℕ))} (h : ∀ y ∈ l', y ∈ effMonomialCone Eff)
    {y : Lam × (BW →₀ ℕ)} (hy : y ∈ l') :
    bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush y ≤
      bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush l'.sum := by
  have h1 := bound_list_le (a := a) (kOf := kOf) (rd := rd)
    hrk hEffTop hk hfincoord hfinpush l' h
  have h2 : bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y ≤
      (l'.map fun z => bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush z).sum :=
    List.single_le_sum (fun x (_ : x ∈ l'.map _) => Nat.zero_le x) _
      (List.mem_map.mpr ⟨y, hy, rfl⟩)
  exact h2.trans h1


theorem boundBase_le_bound {hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y}
    {hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite}
    {hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ)}
    {hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite}
    {hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite}
    {p : Lam × (BW →₀ ℕ)} (hp : p ∈ effMonomialCone Eff) (hp0 : p ≠ 0) :
    boundBase (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush p ≤
      bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush p := by
  have hmem : [p] ∈ decompositionLists hrk hEffTop (p := p) := by
    rw [mem_decompositionLists]
    refine ⟨fun y hy => ?_, by simp⟩
    have hy' : y = p := List.mem_singleton.mp hy
    subst hy'
    exact ⟨hp, hp0⟩
  rw [bound]
  have hle := Finset.le_sup (f := fun fs : List (Lam × (BW →₀ ℕ)) =>
      (fs.map fun y => boundBase (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush y).sum) hmem
  simpa [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] using hle


theorem fiberBound_le_bound {hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y}
    {hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite}
    {hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ)}
    {hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite}
    {hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite}
    {p : Lam × (BW →₀ ℕ)} (hp : p ∈ effMonomialCone Eff) (hp0 : p ≠ 0) :
    fiberBound (a := a) (kOf := kOf) hk hfincoord p.1 p.2 ≤
      bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush p := by
  exact le_trans (le_max_left _ _)
    (boundBase_le_bound (a := a) (kOf := kOf) (rd := rd)
      (hrk := hrk) (hEffTop := hEffTop) (hk := hk)
      (hfincoord := hfincoord) (hfinpush := hfinpush) hp hp0)


theorem kOf_le_bound {hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y}
    {hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite}
    {hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ)}
    {hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite}
    {hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite}
    {hcoordEff : ∀ d : DW, coord d ∈ Eff}
    {hcoordInj : ∀ d : DW, coord d = 0 → d = 0}
    {ha00 : ∀ b : B, a b (0 : DW) 0 = 0}
    {b : B} {d : DW} {m : BW →₀ ℕ} (hab : a b d m ≠ 0) :
    kOf b ≤ (bound (a := a) (kOf := kOf) (rd := rd)
      hrk hEffTop hk hfincoord hfinpush (coord d, m) : ℤ) := by
  let p : Lam × (BW →₀ ℕ) := (coord d, m)
  have hp0 : p ≠ 0 := by
    intro hpzero
    have hcoord : coord d = 0 := congrArg Prod.fst hpzero
    have hm : m = 0 := congrArg Prod.snd hpzero
    have hd0 : d = 0 := hcoordInj d hcoord
    apply hab
    rw [hd0, hm]
    exact ha00 b
  have hcone : p ∈ effMonomialCone Eff :=
    mem_effMonomialCone.mpr (by simpa [p] using hcoordEff d)
  have hfb := fiberBound_spec (a := a) (kOf := kOf) hk hfincoord p.1 p.2 d rfl b hab
  have hle : fiberBound (a := a) (kOf := kOf) hk hfincoord p.1 p.2 ≤
      bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p :=
    fiberBound_le_bound (a := a) (kOf := kOf) (rd := rd)
      (hrk := hrk) (hEffTop := hEffTop) (hk := hk)
      (hfincoord := hfincoord) (hfinpush := hfinpush) hcone hp0
  exact le_trans hfb (by exact_mod_cast hle)


theorem neg_rd_le_bound_push (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite)
    (hpushEff : ∀ y ∈ DZc, push y ∈ Eff)
    (hpushInj : ∀ y ∈ DZc, push y = 0 → y = 0)
    {y : ZG} (hy : y ∈ DZc) :
    -(rd y) ≤ (bound (a := a) (kOf := kOf) (rd := rd)
      hrk hEffTop hk hfincoord hfinpush (push y, 0) : ℤ) := by
  let p : Lam × (BW →₀ ℕ) := (push y, 0)
  have hrd := rd_le_rdFiberBound (rd := rd) hfinpush (l := push y) hy rfl
  change -(rd y) ≤ (bound (a := a) (kOf := kOf) (rd := rd)
    hrk hEffTop hk hfincoord hfinpush p : ℤ)
  by_cases hp0 : p = 0
  · have hpush0 : push y = 0 := congrArg Prod.fst hp0
    have hy0 : y = 0 := hpushInj y hy hpush0
    have hrd0 : rd y = 0 := by rw [hy0, map_zero]
    have hb0 : bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush p = 0 := by
      rw [show p = 0 from hp0]
      exact bound_zero (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush
    rw [hb0, hrd0]
    simp
  · have hcone : p ∈ effMonomialCone Eff :=
      mem_effMonomialCone.mpr (by simpa [p] using hpushEff y hy)
    have hbase : bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush p ≥ boundBase (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush p :=
      boundBase_le_bound (a := a) (kOf := kOf) (rd := rd)
        (hrk := hrk) (hEffTop := hEffTop) (hk := hk)
        (hfincoord := hfincoord) (hfinpush := hfinpush) hcone hp0
    have hrdle : rdFiberBound (rd := rd) hfinpush p.1 ≤
        boundBase (a := a) (kOf := kOf) (rd := rd)
          hrk hEffTop hk hfincoord hfinpush p := le_max_right _ _
    have hfin : -(rd y) ≤ (boundBase (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush p : ℤ) := by
      refine le_trans hrd ?_
      exact_mod_cast hrdle
    have hfin2 : (boundBase (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush p : ℤ) ≤ bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p := by
      exact_mod_cast hbase
    exact le_trans hfin hfin2

end Bound

/-! ### The target cone -/

section TargetCone

variable {Lam : Type u} [AddCommGroup Lam] {BW : Type u} [LinearOrder BW]
  {Eff : AddSubmonoid Lam} {rk : Lam →+ ℤ}
  {ZG : Type u} [AddCommGroup ZG] {B : Type u} [LinearOrder B]
  {DZc : AddSubmonoid ZG} {DW : Type u} [AddCommMonoid DW]
  {coord : DW →+ Lam} {a : B → DW → (BW →₀ ℕ) → ℂ} {kOf : B → ℤ}
  {push : ZG →+ Lam} {rd : ZG →+ ℤ}

/-- The target cone: effective class, controlled equivariant power, arbitrary monomial. -/
noncomputable def targetCone (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite) :
    AddSubmonoid ((Lam × ℤ) × (BW →₀ ℕ)) where
  carrier := {p | p.1.1 ∈ Eff ∧
    -((bound (a := a) (kOf := kOf) (rd := rd)
      hrk hEffTop hk hfincoord hfinpush (p.1.1, p.2) : ℤ)) ≤ p.1.2}
  zero_mem' := by
    refine ⟨Eff.zero_mem, ?_⟩
    show (0 : ℤ) ≥ -((bound (a := a) (kOf := kOf) (rd := rd)
      hrk hEffTop hk hfincoord hfinpush ((0 : Lam), (0 : BW →₀ ℕ)) : ℤ))
    have h3 : bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush ((0 : Lam), (0 : BW →₀ ℕ)) = 0 :=
      bound_zero hrk hEffTop hk hfincoord hfinpush
    rw [h3]
    norm_num
  add_mem' := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨Eff.add_mem hu1 hv1, ?_⟩
    have hsup := bound_superadditive (a := a) (kOf := kOf) (rd := rd)
      hrk hEffTop hk hfincoord hfinpush
      (p := (u.1.1, u.2)) (q := (v.1.1, v.2)) hu1 hv1
    have hsup' : ((bound (a := a) (kOf := kOf) (rd := rd)
          hrk hEffTop hk hfincoord hfinpush (u.1.1, u.2) +
        bound (a := a) (kOf := kOf) (rd := rd)
          hrk hEffTop hk hfincoord hfinpush (v.1.1, v.2) : ℕ) : ℤ) ≤
        ((bound (a := a) (kOf := kOf) (rd := rd)
          hrk hEffTop hk hfincoord hfinpush ((u.1.1 + v.1.1, u.2 + v.2)) : ℕ) : ℤ) := by
      exact_mod_cast hsup
    have hu2' : (u.1.2 : ℤ) ≥ -((bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush (u.1.1, u.2) : ℤ)) := hu2
    have hv2' : (v.1.2 : ℤ) ≥ -((bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush (v.1.1, v.2) : ℤ)) := hv2
    show u.1.2 + v.1.2 ≥
      -((bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush ((u.1.1 + v.1.1, u.2 + v.2)) : ℤ))
    push_cast
    push_cast at hsup' hu2' hv2' ⊢
    linarith

theorem mem_targetCone (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite)
    {p : (Lam × ℤ) × (BW →₀ ℕ)} :
    p ∈ targetCone (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush ↔
      p.1.1 ∈ Eff ∧ -((bound (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush (p.1.1, p.2) : ℤ)) ≤ p.1.2 := by
  rfl

/-- Pairwise decompositions in the target cone are finite. -/
theorem targetCone_pairwise_finite (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite)
    (x : (Lam × ℤ) × (BW →₀ ℕ)) :
    {y | y ∈ targetCone (a := a) (kOf := kOf) (rd := rd)
          hrk hEffTop hk hfincoord hfinpush ∧
        ∃ y' ∈ targetCone (a := a) (kOf := kOf) (rd := rd)
          hrk hEffTop hk hfincoord hfinpush, y + y' = x}.Finite := by
  let lx : Lam := x.1.1
  let qx : ℤ := x.1.2
  let mx : BW →₀ ℕ := x.2
  let P : Set (Lam × (BW →₀ ℕ)) :=
    {p | p ∈ effMonomialCone Eff ∧ ∃ p' ∈ effMonomialCone Eff, p + p' = (lx, mx)}
  have hP : P.Finite := effMonomialCone_pairwise_finite hrk hEffTop (lx, mx)
  let P' : Set (Lam × (BW →₀ ℕ)) :=
    {p' | p' ∈ effMonomialCone Eff ∧ ∃ p ∈ effMonomialCone Eff, p + p' = (lx, mx)}
  have hP' : P'.Finite := by
    have h1 : Set.Finite {p' : Lam × (BW →₀ ℕ) |
        p'.1 ∈ Eff ∧ rk p'.1 ≤ rk lx ∧ p'.2 ≤ mx} := by
      have hprod := (hEffTop (rk lx)).prod (finsupp_le_finite_heat mx)
      refine hprod.subset ?_
      rintro p' ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    refine h1.subset ?_
    rintro p' ⟨hp', p, hp, hsum⟩
    have e1 : p.1 + p'.1 = lx := congrArg Prod.fst hsum
    have e2 : p.2 + p'.2 = mx := congrArg Prod.snd hsum
    have hpnonneg : 0 ≤ rk p.1 := by
      by_cases h : p.1 = 0
      · rw [h, map_zero]
      · exact (hrk p.1 hp h).le
    refine ⟨hp', ?_, fun j => ?_⟩
    · show rk p'.1 ≤ rk lx
      rw [← e1, map_add]
      omega
    · show p'.2 j ≤ mx j
      rw [← e2, Finsupp.add_apply]
      exact Nat.le_add_left _ _
  let B : ℕ := hP.toFinset.sup fun p => bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p
  let B' : ℕ := hP'.toFinset.sup fun p => bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p
  let C : Set ((Lam × (BW →₀ ℕ)) × ℤ) :=
    P ×ˢ Set.Icc (-(B : ℤ)) (qx + (B' : ℤ))
  have hC : C.Finite := hP.prod (Set.finite_Icc _ _)
  have himg : (((fun z : (Lam × (BW →₀ ℕ)) × ℤ =>
      ((z.1.1, z.2), z.1.2)) '' C)).Finite := hC.image _
  refine himg.subset ?_
  rintro y ⟨hyT, y', hy'T, hsum⟩
  obtain ⟨hy1, hy2⟩ := hyT
  obtain ⟨hy'1, hy'2⟩ := hy'T
  have hfst : y.1.1 + y'.1.1 = lx := by
    have h := congrArg (fun z : (Lam × ℤ) × (BW →₀ ℕ) => z.1.1) hsum
    exact h
  have hqsum : y.1.2 + y'.1.2 = qx := by
    have h := congrArg (fun z : (Lam × ℤ) × (BW →₀ ℕ) => z.1.2) hsum
    exact h
  have hsnd : y.2 + y'.2 = mx := congrArg (fun z : (Lam × ℤ) × (BW →₀ ℕ) => z.2) hsum
  have hpy : (y.1.1, y.2) ∈ P := by
    refine ⟨hy1, (y'.1.1, y'.2), hy'1, ?_⟩
    exact Prod.ext hfst hsnd
  have hpy' : (y'.1.1, y'.2) ∈ P' := by
    refine ⟨hy'1, (y.1.1, y.2), hy1, ?_⟩
    exact Prod.ext hfst hsnd
  have hbp : bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (y.1.1, y.2) ≤ (B : ℤ) := by
    have hle := Finset.le_sup (f := fun p : Lam × (BW →₀ ℕ) => bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p)
      ((Set.Finite.mem_toFinset hP).mpr hpy)
    exact_mod_cast hle
  have hbp' : bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (y'.1.1, y'.2) ≤ (B' : ℤ) := by
    have hle := Finset.le_sup (f := fun p : Lam × (BW →₀ ℕ) => bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p)
      ((Set.Finite.mem_toFinset hP').mpr hpy')
    exact_mod_cast hle
  have hyqlo : -(B : ℤ) ≤ y.1.2 := by
    have := hy2
    omega
  have hyqhi : y.1.2 ≤ qx + (B' : ℤ) := by
    have := hy'2
    omega
  refine ⟨((y.1.1, y.2), y.1.2), ?_, rfl⟩
  refine ⟨hpy, hyqlo, ?_⟩
  exact hyqhi

theorem targetCone_finite_lists (hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y)
    (hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite)
    (hk : ∀ (d : DW) (m : BW →₀ ℕ),
      ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ))
    (hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite)
    (hfinpush : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite)
    (x : (Lam × ℤ) × (BW →₀ ℕ))
    (hx : x ∈ targetCone (a := a) (kOf := kOf) (rd := rd)
      hrk hEffTop hk hfincoord hfinpush) :
    {fs : List ((Lam × ℤ) × (BW →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ targetCone (a := a) (kOf := kOf) (rd := rd)
          hrk hEffTop hk hfincoord hfinpush ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  let G := (Lam × ℤ) × (BW →₀ ℕ)
  let lx : Lam := x.1.1
  let qx : ℤ := x.1.2
  let mx : BW →₀ ℕ := x.2
  let lmHom : G →+ (Lam × (BW →₀ ℕ)) :=
    { toFun := fun y => (y.1.1, y.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let qHom : G →+ ℤ :=
    { toFun := fun y => y.1.2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let Bm : ℕ := bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lx, mx)
  let R : ℕ := (familyExponentRank rk (lx, mx)).toNat
  let Mz : ℤ := max 0 (qx + (Bm : ℤ))
  let M : ℕ := Mz.toNat
  let N : ℕ := R + M
  let U : ℤ := max (qx + (N : ℤ) * (Bm : ℤ)) Mz
  let P : Set (Lam × (BW →₀ ℕ)) :=
    {p | p ∈ effMonomialCone Eff ∧ ∃ p' ∈ effMonomialCone Eff, p + p' = (lx, mx)}
  have hP : P.Finite := effMonomialCone_pairwise_finite hrk hEffTop (lx, mx)
  let A : Set G :=
    (fun z : (Lam × (BW →₀ ℕ)) × ℤ => ((z.1.1, z.2), z.1.2)) ''
      (P ×ˢ Set.Icc (-(Bm : ℤ)) U)
  have hA : A.Finite := (hP.prod (Set.finite_Icc _ _)).image _
  refine (finite_lists_bounded A hA N).subset ?_
  intro fs hfs
  obtain ⟨hpart, hsumfs⟩ := hfs
  have hqmap : ∀ l : List G, (l.map qHom).sum = qHom l.sum := by
    intro l
    simpa using List.sum_map_hom l (id : G → G) qHom
  have hlmmap : ∀ l : List G, (l.map lmHom).sum = lmHom l.sum := by
    intro l
    simpa using List.sum_map_hom l (id : G → G) lmHom
  have hq_total : (fs.map qHom).sum = qx := by
    have h := hqmap fs
    rw [hsumfs] at h
    simpa [qHom, qx] using h
  have hlm_total : (fs.map lmHom).sum = (lx, mx) := by
    have h := hlmmap fs
    rw [hsumfs] at h
    simpa [lmHom, lx, mx] using h
  let NZ : G → Prop := fun y => lmHom y ≠ 0
  let fsnz : List G := fs.filter NZ
  let fsz : List G := fs.filter (fun y => ¬ NZ y)
  have hsum_split : fsnz.sum + fsz.sum = fs.sum :=
    List.sum_filter_add_sum_filter_not NZ fs
  have hlm_zero : (fsz.map lmHom).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    simp only [fsz, List.mem_filter] at hy
    have hnot : ¬ NZ y := of_decide_eq_true hy.2
    by_contra hne
    exact hnot hne
  have hlm_nz : (fsnz.map lmHom).sum = (lx, mx) := by
    have hsplit := congrArg lmHom hsum_split
    rw [map_add] at hsplit
    have h1 : (fsnz.map lmHom).sum + (fsz.map lmHom).sum = (fs.map lmHom).sum := by
      rw [hlmmap fsnz, hlmmap fsz, hlmmap fs]
      exact hsplit
    rw [hlm_zero, add_zero] at h1
    exact h1.trans hlm_total
  have hq_split : (fsnz.map qHom).sum + (fsz.map qHom).sum = qx := by
    have hsplit := congrArg qHom hsum_split
    rw [map_add] at hsplit
    have h1 : (fsnz.map qHom).sum + (fsz.map qHom).sum = (fs.map qHom).sum := by
      rw [hqmap fsnz, hqmap fsz, hqmap fs]
      exact hsplit
    exact h1.trans hq_total
  have hfsnz_mem : ∀ y ∈ fsnz, y ∈ fs ∧ lmHom y ≠ 0 := by
    intro y hy
    simp only [fsnz, List.mem_filter] at hy
    exact ⟨hy.1, of_decide_eq_true hy.2⟩
  have hfsz_mem : ∀ y ∈ fsz, y ∈ fs ∧ lmHom y = 0 := by
    intro y hy
    simp only [fsz, List.mem_filter] at hy
    refine ⟨hy.1, ?_⟩
    have hnot : ¬ NZ y := of_decide_eq_true hy.2
    by_contra hne
    exact hnot hne
  have hlp_nz_cone : ∀ p ∈ fsnz.map lmHom, p ∈ effMonomialCone Eff ∧ p ≠ 0 := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    have hyfs := (hfsnz_mem y hy).1
    have hypart := (hpart y hyfs).1
    exact ⟨mem_effMonomialCone.mpr hypart.1, (hfsnz_mem y hy).2⟩
  have hbound_lp : ∀ p ∈ fsnz.map lmHom, bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p ≤ (Bm : ℤ) := by
    intro p hp
    have hle := bound_le_of_mem (a := a) (kOf := kOf) (rd := rd)
      (hrk := hrk) (hEffTop := hEffTop) (hk := hk)
      (hfincoord := hfincoord) (hfinpush := hfinpush)
      (l' := fsnz.map lmHom) (fun q hq => (hlp_nz_cone q hq).1) hp
    have hsum : (fsnz.map lmHom).sum = (lx, mx) := hlm_nz
    rw [hsum] at hle
    simpa [Bm] using hle
  have hq_nz_point : ∀ y ∈ fsnz, -((Bm : ℤ)) ≤ qHom y := by
    intro y hy
    have hyfs := (hfsnz_mem y hy).1
    have hypart := (hpart y hyfs).1
    have hqlo : -((bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ)) ≤ qHom y := by
      simpa [lmHom, qHom] using hypart.2
    have hb := hbound_lp (lmHom y) (List.mem_map.mpr ⟨y, hy, rfl⟩)
    omega
  have hbound_sum_le : (fsnz.map fun y => (bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ)).sum ≤ (Bm : ℤ) := by
    have hle := bound_list_le (a := a) (kOf := kOf) (rd := rd)
      (hrk := hrk) (hEffTop := hEffTop) (hk := hk)
      (hfincoord := hfincoord) (hfinpush := hfinpush)
      (l' := fsnz.map lmHom) (fun q hq => (hlp_nz_cone q hq).1)
    rw [hlm_nz] at hle
    have hle' : (((fsnz.map lmHom).map fun p => bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p).sum) ≤ Bm := by
      simpa [Bm] using hle
    have hcast : ((((fsnz.map lmHom).map fun p => bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p).sum : ℕ) : ℤ) ≤ (Bm : ℤ) := by
      exact_mod_cast hle'
    have heq : ((((fsnz.map lmHom).map fun p => bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush p).sum : ℕ) : ℤ) =
        (fsnz.map fun y => (bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ)).sum := by
      rw [Nat.cast_list_sum, List.map_map, List.map_map]
      rfl
    rw [heq] at hcast
    exact hcast
  have hq_nz_ge_B : -((Bm : ℤ)) ≤ (fsnz.map qHom).sum := by
    have hpoint : ∀ y ∈ fsnz, -((bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ)) ≤ qHom y := by
      intro y hy
      have hypart := (hpart y (hfsnz_mem y hy).1).1
      simpa [lmHom, qHom] using hypart.2
    have hsum := List.sum_le_sum (l := fsnz)
      (f := fun y => -((bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ))) (g := qHom)
      (fun y hy => hpoint y hy)
    have hneg : (fsnz.map fun y => -((bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ))).sum =
        -((fsnz.map fun y => (bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ)).sum) := by
      have hyneg := (List.sum_neg (L := (fsnz.map fun y => (bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ)))).symm
      have hmapneg : (List.map (fun x : ℤ => -x) (fsnz.map fun y => (bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ))) =
          (fsnz.map fun y => -((bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ))) := by
        rw [List.map_map]
        rfl
      rw [hmapneg] at hyneg
      exact hyneg
    rw [hneg] at hsum
    omega
  have hq_z_point : ∀ y ∈ fsz, 1 ≤ qHom y := by
    intro y hy
    have hyfs := (hfsz_mem y hy).1
    have hypart := (hpart y hyfs)
    have hlmeq : lmHom y = 0 := (hfsz_mem y hy).2
    have hqlo : -((bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) : ℤ)) ≤ qHom y := by
      simpa [lmHom, qHom] using hypart.1.2
    have hb0 : bound (a := a) (kOf := kOf) (rd := rd) hrk hEffTop hk hfincoord hfinpush (lmHom y) = 0 := by
      rw [show lmHom y = (0 : Lam × (BW →₀ ℕ)) from hlmeq]
      exact bound_zero (a := a) (kOf := kOf) (rd := rd)
        hrk hEffTop hk hfincoord hfinpush
    rw [hb0] at hqlo
    have hqnonneg : 0 ≤ qHom y := by simpa using hqlo
    have hqne : qHom y ≠ 0 := by
      intro hq0
      apply hypart.2
      have hl0 : y.1.1 = 0 := congrArg Prod.fst hlmeq
      have hm0 : y.2 = 0 := congrArg Prod.snd hlmeq
      exact Prod.ext (Prod.ext hl0 hq0) hm0
    omega
  have hlen_zero_q : (fsz.length : ℤ) ≤ (fsz.map qHom).sum := by
    have h := List.length_le_sum_one_le (l := fsz.map qHom)
      (fun x hx => by
        rw [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hq_z_point y hy)
    simpa [List.length_map] using h
  have hq_z_le : (fsz.map qHom).sum ≤ qx + (Bm : ℤ) := by
    omega
  have hMz_cast : (M : ℤ) = Mz := by
    exact Int.toNat_of_nonneg (le_max_left _ _)
  have hlen_zero_le_M : fsz.length ≤ M := by
    have h1 : (fsz.length : ℤ) ≤ Mz := by
      refine le_trans hlen_zero_q ?_
      exact le_trans hq_z_le (le_max_right _ _)
    rw [← hMz_cast] at h1
    omega
  have hxcone : (lx, mx) ∈ effMonomialCone Eff := mem_effMonomialCone.mpr hx.1
  have hR_cast : (R : ℤ) = familyExponentRank rk (lx, mx) := by
    have hnonneg : 0 ≤ familyExponentRank rk (lx, mx) :=
      familyExponentRank_nonneg hrk hxcone
    exact Int.toNat_of_nonneg hnonneg
  have hlen_nz : fsnz.length ≤ R := by
    have hmemrank : ∀ y ∈ (fsnz.map lmHom).map (fun p => familyExponentRank rk p),
        1 ≤ y := by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      have hpos := familyExponentRank_pos hrk (hlp_nz_cone p hp).1 (hlp_nz_cone p hp).2
      omega
    have hL := List.length_le_sum_one_le hmemrank
    have hsumrank : (((fsnz.map lmHom).map fun p => familyExponentRank rk p).sum) = (R : ℤ) := by
      have h1 := list_familyExponentRank_map_sum (rk := rk) (l' := fsnz.map lmHom)
      rw [hlm_nz] at h1
      exact h1.trans hR_cast.symm
    rw [hsumrank] at hL
    simp only [List.length_map] at hL
    omega
  have hlen_split : fsnz.length + fsz.length = fs.length :=
    List.length_filter_add_length_filter_not NZ fs
  have hlen_total : fs.length ≤ N := by
    have h := Nat.add_le_add hlen_nz hlen_zero_le_M
    omega
  have hq_all_lo : ∀ y ∈ fs, -((Bm : ℤ)) ≤ qHom y := by
    intro y hy
    by_cases hNZ : NZ y
    · have hmem : y ∈ fsnz := by
        simp only [fsnz, List.mem_filter]
        exact ⟨hy, decide_eq_true hNZ⟩
      exact hq_nz_point y hmem
    · have hmem : y ∈ fsz := by
        simp only [fsz, List.mem_filter]
        exact ⟨hy, decide_eq_true hNZ⟩
      have h1 := hq_z_point y hmem
      have hBm0 : 0 ≤ (Bm : ℤ) := Int.natCast_nonneg _
      omega
  have hq_hi_bound : ∀ y ∈ fs, qHom y ≤ qx + (N : ℤ) * (Bm : ℤ) := by
    intro y hy
    have hlist : ∀ z ∈ fs.map qHom, -((Bm : ℤ)) ≤ z := by
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hq_all_lo w hw
    have hmemz : qHom y ∈ fs.map qHom := List.mem_map.mpr ⟨y, hy, rfl⟩
    have h1 := List.forall_le_sum_add_length_mul (B := (Bm : ℤ))
      (Int.natCast_nonneg Bm) hlist hmemz
    rw [hq_total, List.length_map] at h1
    have hlen_le : (fs.length : ℤ) ≤ (N : ℤ) := by exact_mod_cast hlen_total
    have hBm0 : 0 ≤ (Bm : ℤ) := Int.natCast_nonneg _
    have h2 : (fs.length : ℤ) * (Bm : ℤ) ≤ (N : ℤ) * (Bm : ℤ) :=
      mul_le_mul_of_nonneg_right hlen_le hBm0
    linarith
  refine ⟨hlen_total, ?_⟩
  intro y hy
  have hypart := (hpart y hy)
  have hpcone : lmHom y ∈ effMonomialCone Eff := mem_effMonomialCone.mpr hypart.1.1
  have hpP : lmHom y ∈ P := by
    by_cases hzero : lmHom y = 0
    · refine ⟨hpcone, (lx, mx), hxcone, ?_⟩
      rw [hzero, zero_add]
    · have hy_nz : y ∈ fsnz := by
        simp only [fsnz, List.mem_filter]
        exact ⟨hy, decide_eq_true hzero⟩
      have hmemlp : lmHom y ∈ fsnz.map lmHom := List.mem_map.mpr ⟨y, hy_nz, rfl⟩
      have hpair := effMonomialCone_mem_pairwise_of_mem_sum hrk hEffTop
        (fsnz.map lmHom) (fun q hq => (hlp_nz_cone q hq).1) hmemlp
      rw [hlm_nz] at hpair
      exact hpair
  refine ⟨(lmHom y, qHom y), ?_, ?_⟩
  · refine ⟨hpP, hq_all_lo y hy, ?_⟩
    exact le_trans (hq_hi_bound y hy) (le_max_left _ _)
  · rfl

end TargetCone

/-! ### Bundled abstract data -/

/-- The abstract data of the center substitution kernel: effective classes and ranks on
`Lam` and `ZG`, the coordinate and push maps, the input coefficient family `a`, the weight
functions, and the hypotheses (4.1)-(4.5) of the plan. Only the zero fiber of the push map
on effective classes is required to be trivial. -/
structure CenterSubstitutionData where
  Lam : Type u
  instLam : AddCommGroup Lam
  BW : Type u
  instBW : LinearOrder BW
  Eff : AddSubmonoid Lam
  rk : Lam →+ ℤ
  ZG : Type u
  instZG : AddCommGroup ZG
  B : Type u
  instB : LinearOrder B
  DZc : AddSubmonoid ZG
  RK : ZG →+ ℤ
  DW : Type u
  instDW : AddCommMonoid DW
  coord : DW →+ Lam
  a : B → DW → (BW →₀ ℕ) → ℂ
  kOf : B → ℤ
  push : ZG →+ Lam
  rd : ZG →+ ℤ
  θW : BW → ℤ
  labelDegree : B → ℤ
  wB : B → ℤ
  degLam : Lam →+ ℤ
  wtZ : ZG →+ ℤ
  hrk : ∀ y ∈ Eff, y ≠ 0 → 0 < rk y
  hEffTop : ∀ n : ℤ, {y ∈ Eff | rk y ≤ n}.Finite
  hDZrk : ∀ y ∈ DZc, y ≠ 0 → 0 < RK y
  hDZTop : ∀ n : ℤ, {y ∈ DZc | RK y ≤ n}.Finite
  hpushEff : ∀ y ∈ DZc, push y ∈ Eff
  hpushInj : ∀ y ∈ DZc, push y = 0 → y = 0
  hpushFin : ∀ l : Lam, {y ∈ DZc | push y = l}.Finite
  hcoordEff : ∀ d : DW, coord d ∈ Eff
  hcoordInj : ∀ d : DW, coord d = 0 → d = 0
  hfincoord : ∀ l : Lam, {d : DW | coord d = l}.Finite
  hk : ∀ (d : DW) (m : BW →₀ ℕ),
    ∃ c : ℕ, ∀ b : B, a b d m ≠ 0 → (kOf b : ℤ) ≤ (c : ℤ)
  hkfin : ∀ (d : DW) (m : BW →₀ ℕ) (k : ℤ),
    {b : B | kOf b = k ∧ a b d m ≠ 0}.Finite
  ha00 : ∀ b : B, a b (0 : DW) 0 = 0
  hdeg : ∀ (b : B) (d : DW) (m : BW →₀ ℕ), a b d m ≠ 0 →
    wB b - 2 * kOf b = degLam (coord d) +
      m.sum (fun x n => (n : ℤ) * θW x)
  hparity : ∀ (b : B) (d : DW) (m : BW →₀ ℕ), a b d m ≠ 0 →
    (Odd (labelDegree b) ↔ Odd (m.sum (fun x n => (n : ℤ) * θW x)))
  hwtZ : ∀ y ∈ DZc, degLam (push y) - 2 * rd y = wtZ y

attribute [instance] CenterSubstitutionData.instLam CenterSubstitutionData.instBW
  CenterSubstitutionData.instZG CenterSubstitutionData.instB CenterSubstitutionData.instDW

namespace CenterSubstitutionData

variable (D : CenterSubstitutionData.{u})

/-- The signed convolution ring of the bulk input families (transparent alias). -/
noncomputable abbrev inputTwist : TwistData (D.Lam × (D.BW →₀ ℕ)) :=
  familyTwist D.θW (effMonomialCone D.Eff)
    (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x (mem_effMonomialCone.mp hx))

/-- The source signed convolution ring (transparent alias). -/
noncomputable abbrev sourceTwist : TwistData ((D.ZG × ℤ) × (D.B →₀ ℕ)) :=
  familyTwist D.labelDegree (ndCone (DZc := D.DZc))
    (fun x hx => ndCone_finite_lists D.hDZrk D.hDZTop x hx)

/-- The target signed convolution ring (transparent alias). -/
noncomputable abbrev targetTwist : TwistData ((D.Lam × ℤ) × (D.BW →₀ ℕ)) :=
  familyTwist D.θW
    (targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin)
    (fun x hx => targetCone_finite_lists (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x hx)

/-- Membership in the input twist ring is membership of the first factor in the effective cone. -/
theorem inputTwist_mem (s : D.Lam × (D.BW →₀ ℕ)) :
    s ∈ D.inputTwist.K ↔ s ∈ effMonomialCone D.Eff :=
  familyTwist_mem_K D.θW (effMonomialCone D.Eff)
    (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x
      (mem_effMonomialCone.mp hx)) s

/-- The good exponents of the input ring are those without repeated odd θW letters. -/
theorem inputTwist_good (s : D.Lam × (D.BW →₀ ℕ)) :
    D.inputTwist.good s ↔ ∀ j, Odd (D.θW j) → s.2 j ≤ 1 :=
  familyTwist_good D.θW (effMonomialCone D.Eff)
    (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x
      (mem_effMonomialCone.mp hx)) s

/-- The sign of the input ring is the Koszul sign for θW. -/
theorem inputTwist_sgn (p q : D.Lam × (D.BW →₀ ℕ)) :
    D.inputTwist.sgn p q = (-1 : ℂ) ^ bulkCrossExp D.θW p.2 q.2 :=
  familyTwist_sgn D.θW (effMonomialCone D.Eff)
    (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x
      (mem_effMonomialCone.mp hx)) p q

/-- Membership in the source twist ring is membership in the source cone. -/
theorem sourceTwist_mem (p : (D.ZG × ℤ) × (D.B →₀ ℕ)) :
    p ∈ D.sourceTwist.K ↔ p ∈ ndCone (DZc := D.DZc) :=
  familyTwist_mem_K D.labelDegree (ndCone (DZc := D.DZc))
    (fun x hx => ndCone_finite_lists D.hDZrk D.hDZTop x hx) p

/-- The good exponents of the source ring are those without repeated odd label letters. -/
theorem sourceTwist_good (p : (D.ZG × ℤ) × (D.B →₀ ℕ)) :
    D.sourceTwist.good p ↔ ∀ b, Odd (D.labelDegree b) → p.2 b ≤ 1 :=
  familyTwist_good D.labelDegree (ndCone (DZc := D.DZc))
    (fun x hx => ndCone_finite_lists D.hDZrk D.hDZTop x hx) p

/-- The sign of the source ring is the Koszul sign for labelDegree. -/
theorem sourceTwist_sgn (p q : (D.ZG × ℤ) × (D.B →₀ ℕ)) :
    D.sourceTwist.sgn p q = (-1 : ℂ) ^ bulkCrossExp D.labelDegree p.2 q.2 :=
  familyTwist_sgn D.labelDegree (ndCone (DZc := D.DZc))
    (fun x hx => ndCone_finite_lists D.hDZrk D.hDZTop x hx) p q

/-- Membership in the target twist ring is membership in the target cone. -/
theorem targetTwist_mem (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    q ∈ D.targetTwist.K ↔ q ∈ targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin :=
  familyTwist_mem_K D.θW
    (targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin)
    (fun x hx => targetCone_finite_lists (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x hx) q

/-- The good exponents of the target ring are those without repeated odd θW letters. -/
theorem targetTwist_good (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    D.targetTwist.good q ↔ ∀ j, Odd (D.θW j) → q.2 j ≤ 1 :=
  familyTwist_good D.θW
    (targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin)
    (fun x hx => targetCone_finite_lists (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x hx) q

/-- The sign of the target ring is the Koszul sign for θW. -/
theorem targetTwist_sgn (p q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    D.targetTwist.sgn p q = (-1 : ℂ) ^ bulkCrossExp D.θW p.2 q.2 :=
  familyTwist_sgn D.θW
    (targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin)
    (fun x hx => targetCone_finite_lists (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x hx) p q

/-- The coefficient of the input series of a letter `b` at the exponent `(l, m)`, summed over
the finite fibre of `coord` over `l`. -/
noncomputable def alphaCoeff (b : D.B) (s : D.Lam × (D.BW →₀ ℕ)) : ℂ :=
  ∑ d ∈ (D.hfincoord s.1).toFinset, D.a b d s.2

/-- The input family of a letter, as a series in the bulk input ring. -/
noncomputable def alpha (b : D.B) : TwistSeries D.inputTwist :=
  familySeries D.θW (effMonomialCone D.Eff)
    (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x (mem_effMonomialCone.mp hx))
    (D.alphaCoeff b)

/-- The monomial at the pushed center class, as a series in the bulk input ring. -/
noncomputable def pushSeries (dZ : D.ZG) : TwistSeries D.inputTwist :=
  familySeries D.θW (effMonomialCone D.Eff)
    (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x (mem_effMonomialCone.mp hx))
    (fun s => if s = (D.push dZ, 0) then 1 else 0)

/-- The coefficient `kappa (dZ, e) (l, m)` of the kernel. -/
noncomputable def kappa (dZ : D.ZG) (e : D.B →₀ ℕ) (p : D.Lam × (D.BW →₀ ℕ)) : ℂ :=
  ((D.pushSeries dZ) * superMonomial (D.alpha) e).coeff p

/-- The matrix entry of the substitution kernel. -/
noncomputable def kernelCoeff (p : (D.ZG × ℤ) × (D.B →₀ ℕ))
    (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) : ℂ :=
  if q.1.2 = D.rd p.1.1 + p.1.2 - p.2.sum (fun b n => (n : ℤ) * D.kOf b) then
    D.kappa p.1.1 p.2 (q.1.1, q.2)
  else 0

/-- The source weight. -/
def sourceWeight (p : (D.ZG × ℤ) × (D.B →₀ ℕ)) : ℤ :=
  D.wtZ p.1.1 - 2 * p.1.2 + p.2.sum (fun b n => (n : ℤ) * D.wB b)

/-- The target weight. -/
def targetWeight (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) : ℤ :=
  D.degLam q.1.1 - 2 * q.1.2 + q.2.sum (fun a n => (n : ℤ) * D.θW a)

/-! ### Coefficient properties of the input families -/

theorem alpha_coeff (b : D.B) (s : D.Lam × (D.BW →₀ ℕ)) :
    (D.alpha b).coeff s =
      if s ∈ D.inputTwist.K ∧ D.inputTwist.good s then D.alphaCoeff b s else 0 := by
  rw [alpha, familySeries_coeff]

theorem pushSeries_coeff (dZ : D.ZG) (s : D.Lam × (D.BW →₀ ℕ)) :
    (D.pushSeries dZ).coeff s =
      if s ∈ D.inputTwist.K ∧ D.inputTwist.good s then
        (if s = (D.push dZ, 0) then 1 else 0) else 0 := by
  rw [pushSeries, familySeries_coeff]

theorem alpha_coeff_ne_zero_imp {b : D.B} {s : D.Lam × (D.BW →₀ ℕ)}
    (h : (D.alpha b).coeff s ≠ 0) :
    s ∈ effMonomialCone D.Eff ∧
      (∀ j, Odd (D.θW j) → s.2 j ≤ 1) ∧
      ∃ d : D.DW, D.coord d = s.1 ∧ D.a b d s.2 ≠ 0 := by
  rw [alpha_coeff] at h
  have hEA := fun (x : D.Lam × (D.BW →₀ ℕ)) (hx : x ∈ effMonomialCone D.Eff) =>
    effMonomialCone_finite_lists D.hrk D.hEffTop x hx
  by_cases hs : s ∈ D.inputTwist.K ∧ D.inputTwist.good s
  · rw [if_pos hs] at h
    have hK : s ∈ effMonomialCone D.Eff :=
      (familyTwist_mem_K D.θW (effMonomialCone D.Eff) hEA s).mp hs.1
    have hgood : ∀ j, Odd (D.θW j) → s.2 j ≤ 1 :=
      (familyTwist_good D.θW (effMonomialCone D.Eff) hEA s).mp hs.2
    have hsum : ∑ d ∈ (D.hfincoord s.1).toFinset, D.a b d s.2 ≠ 0 := h
    obtain ⟨d, hdmem, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hd : D.coord d = s.1 := (Set.Finite.mem_toFinset (D.hfincoord s.1)).mp hdmem
    exact ⟨hK, hgood, d, hd, hdne⟩
  · rw [if_neg hs] at h
    exact absurd rfl h

theorem alpha_supercomm (b₁ b₂ : D.B) :
    D.alpha b₁ * D.alpha b₂ =
      superSwapSign D.labelDegree b₁ b₂ • (D.alpha b₂ * D.alpha b₁) := by
  refine TwistSeries.mul_eq_smul_mul (T := D.inputTwist)
    (D.alpha b₁) (D.alpha b₂) (superSwapSign D.labelDegree b₁ b₂) ?_
  intro p q hp hq hgood
  obtain ⟨_, _, d₁, hcoord₁, ha₁⟩ := D.alpha_coeff_ne_zero_imp hp
  obtain ⟨_, _, d₂, hcoord₂, ha₂⟩ := D.alpha_coeff_ne_zero_imp hq
  have htest1 : D.a b₁ d₁ p.2 ≠ 0 := ha₁
  have hpar1 := D.hparity b₁ d₁ p.2
  have hp1 : Odd (D.labelDegree b₁) ↔
      Odd (p.2.sum (fun x n => (n : ℤ) * D.θW x)) := hpar1 htest1
  have htest2 : D.a b₂ d₂ q.2 ≠ 0 := ha₂
  have hpar2 := D.hparity b₂ d₂ q.2
  have hq1 : Odd (D.labelDegree b₂) ↔
      Odd (q.2.sum (fun x n => (n : ℤ) * D.θW x)) := hpar2 htest2
  have h1 : Odd (D.labelDegree b₁) ↔ Odd (bulkOddExp D.θW p.2) :=
    hp1.trans (bulkOddExp_parity D.θW p.2)
  have h2 : Odd (D.labelDegree b₂) ↔ Odd (bulkOddExp D.θW q.2) :=
    hq1.trans (bulkOddExp_parity D.θW q.2)
  have hgood' : ∀ j, Odd (D.θW j) → (p.2 + q.2) j ≤ 1 := by
    have hg := (familyTwist_good D.θW (effMonomialCone D.Eff)
      (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x (mem_effMonomialCone.mp hx))
      (p + q)).mp hgood
    simpa [Finsupp.add_apply] using hg
  have hsign := neg_one_pow_bulkCrossExp_swap D.θW p.2 q.2 hgood' h1 h2
  have hsgn1 : D.inputTwist.sgn p q =
      (-1 : ℂ) ^ bulkCrossExp D.θW p.2 q.2 := by
    rw [inputTwist]
    exact familyTwist_sgn D.θW (effMonomialCone D.Eff)
      (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x (mem_effMonomialCone.mp hx))
      p q
  have hsgn2 : D.inputTwist.sgn q p =
      (-1 : ℂ) ^ bulkCrossExp D.θW q.2 p.2 := by
    rw [inputTwist]
    exact familyTwist_sgn D.θW (effMonomialCone D.Eff)
      (fun x hx => effMonomialCone_finite_lists D.hrk D.hEffTop x (mem_effMonomialCone.mp hx))
      q p
  rw [hsgn1, hsgn2, superSwapSign_def D.labelDegree b₁ b₂]
  exact hsign

theorem superMonomial_coeff_exists (e : D.B →₀ ℕ) (s : D.Lam × (D.BW →₀ ℕ))
    (h : (superMonomial D.alpha e).coeff s ≠ 0) :
    ∃ l : List (D.B × (D.Lam × (D.BW →₀ ℕ))),
      ((l.map Prod.fst : List D.B) : Multiset D.B) = e.toMultiset ∧
      (∀ x ∈ l, x.2 ∈ effMonomialCone D.Eff ∧ (D.alpha x.1).coeff x.2 ≠ 0) ∧
      (l.map Prod.snd).sum = s := by
  refine superMonomial_induction
    (p := fun e => ∀ s : D.Lam × (D.BW →₀ ℕ),
      (superMonomial D.alpha e).coeff s ≠ 0 →
      ∃ l : List (D.B × (D.Lam × (D.BW →₀ ℕ))),
        ((l.map Prod.fst : List D.B) : Multiset D.B) = e.toMultiset ∧
        (∀ x ∈ l, x.2 ∈ effMonomialCone D.Eff ∧ (D.alpha x.1).coeff x.2 ≠ 0) ∧
        (l.map Prod.snd).sum = s) ?_ ?_ e s h
  · intro s h
    rw [superMonomial_zero, TwistSeries.coeff_one] at h
    have hs : s = 0 := by
      by_contra h0
      exact h (ite_eq_right h0)
    subst hs
    exact ⟨[], by simp, by simp, by simp⟩
  · intro P i hi ih s h
    rw [superMonomial_add_single_of_le D.alpha P i hi] at h
    obtain ⟨⟨s1, s2⟩, hpanti, h1, h2⟩ :=
      TwistSeries.exists_of_coeff_mul_ne_zero (D.alpha i) (superMonomial D.alpha P) s h
    obtain ⟨l2, hml2, hcl2, hsl2⟩ := ih s2 h2
    obtain ⟨hs1cone, hgood, d, hd, hdne⟩ := D.alpha_coeff_ne_zero_imp h1
    have hanti := (D.inputTwist.mem_anti s (s1, s2)).mp hpanti
    refine ⟨(i, s1) :: l2, ?_, ?_, ?_⟩
    · have hcons : (((((i, s1) :: l2).map Prod.fst : List D.B)) : Multiset D.B) =
          (i ::ₘ ((l2.map Prod.fst : List D.B) : Multiset D.B)) := by
        simp [Multiset.cons_coe]
      rw [hcons, hml2, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul,
        add_comm, Multiset.singleton_add]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact ⟨hs1cone, h1⟩
      · exact hcl2 x hx2
    · rw [List.map_cons, List.sum_cons, hsl2]
      exact hanti.2.2

theorem pushSeries_coeff_ne_zero_imp {dZ : D.ZG} {s : D.Lam × (D.BW →₀ ℕ)}
    (h : (D.pushSeries dZ).coeff s ≠ 0) :
    s = (D.push dZ, 0) ∧ D.push dZ ∈ D.Eff := by
  rw [pushSeries_coeff] at h
  have hEA := fun (x : D.Lam × (D.BW →₀ ℕ)) (hx : x ∈ effMonomialCone D.Eff) =>
    effMonomialCone_finite_lists D.hrk D.hEffTop x hx
  by_cases hc : s ∈ D.inputTwist.K ∧ D.inputTwist.good s
  · rw [if_pos hc] at h
    by_cases heq : s = (D.push dZ, 0)
    · subst heq
      have hscone : (D.push dZ, 0) ∈ effMonomialCone D.Eff :=
        (familyTwist_mem_K D.θW (effMonomialCone D.Eff) hEA (D.push dZ, 0)).mp hc.1
      exact ⟨rfl, mem_effMonomialCone.mp hscone⟩
    · rw [if_neg heq] at h
      exact absurd rfl h
  · rw [if_neg hc] at h
    exact absurd rfl h

theorem kappa_ne_zero_exists (dZ : D.ZG) (e : D.B →₀ ℕ)
    (p : D.Lam × (D.BW →₀ ℕ)) (h : D.kappa dZ e p ≠ 0) :
    ∃ l : List (D.B × (D.Lam × (D.BW →₀ ℕ))),
      ((l.map Prod.fst : List D.B) : Multiset D.B) = e.toMultiset ∧
      (∀ x ∈ l, x.2 ∈ effMonomialCone D.Eff ∧
        ∃ d : D.DW, D.coord d = x.2.1 ∧ D.a x.1 d x.2.2 ≠ 0) ∧
      (D.push dZ, 0) + (l.map Prod.snd).sum = p ∧ D.push dZ ∈ D.Eff := by
  rw [kappa] at h
  obtain ⟨⟨p1, p2⟩, hpanti, h1, h2⟩ :=
    TwistSeries.exists_of_coeff_mul_ne_zero (D.pushSeries dZ) (superMonomial D.alpha e) p h
  obtain ⟨hp1eq, hpushEff⟩ := D.pushSeries_coeff_ne_zero_imp h1
  obtain ⟨l, hml, hcl, hsl⟩ := D.superMonomial_coeff_exists e p2 h2
  have hanti := (D.inputTwist.mem_anti p (p1, p2)).mp hpanti
  have hsum : (D.push dZ, 0) + (l.map Prod.snd).sum = p := by
    rw [hsl, ← hp1eq]
    exact hanti.2.2
  refine ⟨l, hml, ?_, hsum, hpushEff⟩
  intro x hx
  obtain ⟨hxcone, hxne⟩ := hcl x hx
  obtain ⟨_, _, d, hd, hab⟩ := D.alpha_coeff_ne_zero_imp hxne
  exact ⟨hxcone, d, hd, hab⟩

theorem kappa_zero_e (dZ : D.ZG) (hdZ : dZ ∈ D.DZc)
    (p : D.Lam × (D.BW →₀ ℕ)) :
    D.kappa dZ 0 p = if p = (D.push dZ, 0) then 1 else 0 := by
  rw [kappa, superMonomial_zero, mul_one, pushSeries_coeff]
  have hEA := fun (x : D.Lam × (D.BW →₀ ℕ)) (hx : x ∈ effMonomialCone D.Eff) =>
    effMonomialCone_finite_lists D.hrk D.hEffTop x hx
  by_cases hp : p = (D.push dZ, 0)
  · have hpK : p ∈ D.inputTwist.K := by
      rw [hp]
      exact (familyTwist_mem_K D.θW (effMonomialCone D.Eff) hEA (D.push dZ, 0)).mpr
        (mem_effMonomialCone.mpr (D.hpushEff dZ hdZ))
    have hpgood : D.inputTwist.good p := by
      rw [hp]
      exact (familyTwist_good D.θW (effMonomialCone D.Eff) hEA (D.push dZ, 0)).mpr
        (by intro j hj; simp)
    rw [if_pos ⟨hpK, hpgood⟩]
  · simp [hp]

theorem kappa_zero_zero (dZ : D.ZG) (hdZ : dZ ∈ D.DZc) (e : D.B →₀ ℕ)
    (h : D.kappa dZ e (0, 0) ≠ 0) : dZ = 0 ∧ e = 0 := by
  classical
  obtain ⟨l, hml, hcl, hsum, hpushEff⟩ := D.kappa_ne_zero_exists dZ e (0, 0) h
  let cs := l.map Prod.snd
  let full := (D.push dZ, 0) :: cs
  have hfull_sum : full.sum = ((0 : D.Lam), (0 : D.BW →₀ ℕ)) := by
    simpa [full, cs] using hsum
  have hfull_cone : ∀ y ∈ full, y ∈ effMonomialCone D.Eff := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hycs
    · exact mem_effMonomialCone.mpr hpushEff
    · rw [List.mem_map] at hycs
      obtain ⟨x, hx, rfl⟩ := hycs
      exact (hcl x hx).1
  have hrank_sum : (full.map fun y => familyExponentRank D.rk y).sum = 0 := by
    rw [list_familyExponentRank_map_sum, hfull_sum, familyExponentRank_apply]
    simp
  have hrank_nonneg : ∀ x ∈ full.map fun y => familyExponentRank D.rk y, 0 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact familyExponentRank_nonneg D.hrk (hfull_cone y hy)
  have hrank_zero : ∀ x ∈ full.map fun y => familyExponentRank D.rk y, x = 0 :=
    fun x hx => List.eq_zero_of_mem_of_sum_eq_zero hrank_nonneg hrank_sum x hx
  have hp0_rank : familyExponentRank D.rk (D.push dZ, (0 : D.BW →₀ ℕ)) = 0 := by
    apply hrank_zero
    exact List.mem_map.mpr ⟨(D.push dZ, (0 : D.BW →₀ ℕ)), List.mem_cons_self, rfl⟩
  have hpush_rank : D.rk (D.push dZ) = 0 := by
    rw [familyExponentRank_apply] at hp0_rank
    simpa using hp0_rank
  have hpush_zero : D.push dZ = 0 := by
    by_contra hne
    have hpos := D.hrk (D.push dZ) hpushEff hne
    omega
  have hdZz : dZ = 0 := D.hpushInj dZ hdZ hpush_zero
  have hno_l : ∀ x ∈ l, False := by
    intro x hx
    have hxcs : x.2 ∈ cs := by
      apply List.mem_map.mpr
      exact ⟨x, hx, rfl⟩
    have hxrank : familyExponentRank D.rk x.2 = 0 := by
      apply hrank_zero
      exact List.mem_map.mpr ⟨x.2, List.mem_cons_of_mem _ hxcs, rfl⟩
    have hxcone : x.2 ∈ effMonomialCone D.Eff := (hcl x hx).1
    have hxzero : x.2 = 0 := by
      by_contra hne
      have hpos := familyExponentRank_pos D.hrk hxcone hne
      omega
    obtain ⟨_, d, hd, hab⟩ := hcl x hx
    have hcoord0 : D.coord d = 0 := by rw [hd, hxzero]; rfl
    have hd0 : d = 0 := D.hcoordInj d hcoord0
    have hm0 : x.2.2 = 0 := by rw [hxzero]; rfl
    apply hab
    rw [hd0, hm0]
    exact D.ha00 x.1
  have hl : l = [] := by
    cases l with
    | nil => rfl
    | cons x xs => exact absurd (hno_l x List.mem_cons_self) id
  have he_multiset : e.toMultiset = 0 := by
    rw [hl] at hml
    simpa using hml.symm
  have he : e = 0 := by
    have h' := (Finsupp.toMultiset_eq_iff (f := e) (s := (0 : Multiset D.B))).mp he_multiset
    simpa using h'
  exact ⟨hdZz, he⟩

theorem kappa_left_mem_eff (dZ : D.ZG) (e : D.B →₀ ℕ) (l : D.Lam)
    (m : D.BW →₀ ℕ) (h : D.kappa dZ e (l, m) ≠ 0) : l ∈ D.Eff := by
  obtain ⟨ls, hml, hcl, hsum, hpushEff⟩ := D.kappa_ne_zero_exists dZ e (l, m) h
  let cs := ls.map Prod.snd
  have hfull_sum : (D.push dZ, 0) + cs.sum = (l, m) := by
    simpa [cs] using hsum
  have hfst := congrArg Prod.fst hfull_sum
  have hfst' : D.push dZ + cs.sum.1 = l := by simpa using hfst
  let fstHom : D.Lam × (D.BW →₀ ℕ) →+ D.Lam :=
    { toFun := fun p => p.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsum_chunks : (ls.map fun x => x.2.1).sum = cs.sum.1 := by
    have hmap : (ls.map fun x => x.2.1) = cs.map fstHom := by
      show (ls.map fun x => x.2.1) = (ls.map Prod.snd).map fstHom
      rw [List.map_map]
      rfl
    rw [hmap]
    have h := List.sum_map_hom cs (id : D.Lam × (D.BW →₀ ℕ) → D.Lam × (D.BW →₀ ℕ)) fstHom
    simpa [fstHom] using h
  have hsum_chunks_mem : (ls.map fun x => x.2.1).sum ∈ D.Eff := by
    apply D.Eff.list_sum_mem
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact mem_effMonomialCone.mp (hcl x hx).1
  rw [← hfst', ← hsum_chunks]
  exact D.Eff.add_mem hpushEff hsum_chunks_mem
theorem le_targetCone_of_kappa (dZ : D.ZG) (hdZ : dZ ∈ D.DZc) (x : ℤ) (hx : 0 ≤ x)
    (e : D.B →₀ ℕ) (l : D.Lam) (m : D.BW →₀ ℕ)
    (hκ : D.kappa dZ e (l, m) ≠ 0) :
    -((bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (l, m) : ℤ)) ≤
      D.rd dZ + x - e.sum (fun b n => (n : ℤ) * D.kOf b) := by
  obtain ⟨ls, hml, hcl, hsum, hpushEff⟩ := D.kappa_ne_zero_exists dZ e (l, m) hκ
  let bs := ls.map Prod.fst
  let cs := ls.map Prod.snd
  have hml_bs : ((bs : List D.B) : Multiset D.B) = e.toMultiset := by
    simpa [bs] using hml
  have hS_eq : e.sum (fun b n => (n : ℤ) * D.kOf b) = (bs.map D.kOf).sum := by
    exact (sum_map_of_toMultiset_eq_int bs e D.kOf hml_bs).symm
  have hS_le : e.sum (fun b n => (n : ℤ) * D.kOf b) ≤
      (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)).sum := by
    rw [hS_eq]
    have hbs_eq : (bs.map D.kOf).sum = (ls.map fun x => D.kOf x.1).sum := by
      rw [List.map_map]; rfl
    have hcs_eq : (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)).sum =
        (ls.map fun x => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x.2 : ℤ)).sum := by
      rw [List.map_map]; rfl
    rw [hbs_eq, hcs_eq]
    apply List.sum_le_sum
    intro x hx
    obtain ⟨hcone, d, hd, hab⟩ := hcl x hx
    have hbound := kOf_le_bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin)
      (hcoordEff := D.hcoordEff) (hcoordInj := D.hcoordInj) (ha00 := D.ha00) hab
    rw [hd] at hbound
    exact hbound
  let full : List (D.Lam × (D.BW →₀ ℕ)) := (D.push dZ, 0) :: cs
  have hfull_sum : full.sum = (l, m) := by
    simpa [full, cs] using hsum
  have hfull_cone : ∀ y ∈ full, y ∈ effMonomialCone D.Eff := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hycs
    · exact mem_effMonomialCone.mpr hpushEff
    · rw [List.mem_map] at hycs
      obtain ⟨x, hx, rfl⟩ := hycs
      exact (hcl x hx).1
  have hfull_nat := bound_list_le (a := D.a) (kOf := D.kOf) (rd := D.rd)
    (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
    (hfincoord := D.hfincoord) (hfinpush := D.hpushFin)
    full hfull_cone
  rw [hfull_sum] at hfull_nat
  have hfull_le : ((bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (D.push dZ, 0) : ℕ) : ℤ) +
      (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)).sum ≤
      (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (l, m) : ℤ) := by
    have hnat : bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (D.push dZ, 0) +
        (cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum ≤
        bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (l, m) := by
      have hmap : (full.map fun y => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y).sum =
          bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (D.push dZ, 0) +
            (cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum := by
        simp [full, List.map_cons, List.sum_cons]
      rwa [hmap] at hfull_nat
    have hcast : (((bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (D.push dZ, 0) +
        (cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum : ℕ)) : ℤ) ≤
        (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (l, m) : ℤ) := by
      exact_mod_cast hnat
    have hlistcast : (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)).sum =
        (((cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum : ℕ) : ℤ) := by
      have hmap : (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)) =
          (cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).map
            (fun n : ℕ => (n : ℤ)) := by
        simp [List.map_map]
      rw [hmap, ← Nat.cast_list_sum]
    calc
      ((bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (D.push dZ, 0) : ℕ) : ℤ) +
          (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)).sum
          = ((bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (D.push dZ, 0) +
              (cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum : ℕ) : ℤ) := by
            rw [Nat.cast_add, hlistcast]
      _ ≤ (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (l, m) : ℤ) := hcast
  have hrd := neg_rd_le_bound_push (a := D.a) (kOf := D.kOf) (rd := D.rd)
    D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin D.hpushEff D.hpushInj hdZ
  have hx0 : (0 : ℤ) ≤ x := hx
  linarith
theorem kernelCoeff_ne_zero_imp {p : (D.ZG × ℤ) × (D.B →₀ ℕ)}
    {q : (D.Lam × ℤ) × (D.BW →₀ ℕ)} (h : D.kernelCoeff p q ≠ 0) :
    q.1.2 = D.rd p.1.1 + p.1.2 - p.2.sum (fun b n => (n : ℤ) * D.kOf b) ∧
      D.kappa p.1.1 p.2 (q.1.1, q.2) ≠ 0 := by
  rw [kernelCoeff] at h
  by_cases hcond : q.1.2 = D.rd p.1.1 + p.1.2 -
      p.2.sum (fun b n => (n : ℤ) * D.kOf b)
  · rw [if_pos hcond] at h
    exact ⟨hcond, h⟩
  · rw [if_neg hcond] at h
    exact absurd rfl h

/-! ### Finiteness of the source columns and the substitution kernel -/

theorem sourceSet_finite {q : (D.Lam × ℤ) × (D.BW →₀ ℕ)}
    (hq : q ∈ D.targetTwist.K) (hqg : D.targetTwist.good q) :
    {p : (D.ZG × ℤ) × (D.B →₀ ℕ) | p ∈ D.sourceTwist.K ∧ D.sourceTwist.good p ∧
      D.kernelCoeff p q ≠ 0}.Finite := by
  classical
  let ql : D.Lam := q.1.1
  let qv : ℤ := q.1.2
  let qm : D.BW →₀ ℕ := q.2
  let TC : AddSubmonoid ((D.Lam × ℤ) × (D.BW →₀ ℕ)) :=
    targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
  let hTC : ∀ x ∈ TC,
      {fs : List ((D.Lam × ℤ) × (D.BW →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ TC ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
    fun x hx => targetCone_finite_lists (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x hx
  have hqK : q ∈ TC :=
    (familyTwist_mem_K D.θW TC hTC q).mp hq
  have hqparts := (mem_targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
    D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (p := q)).mp hqK
  have hql_eff : ql ∈ D.Eff := hqparts.1
  let Bm : ℕ := bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (ql, qm)
  have hq_lo : -((Bm : ℤ)) ≤ qv := hqparts.2
  have hq_good : ∀ j, Odd (D.θW j) → qm j ≤ 1 :=
    (familyTwist_good D.θW TC hTC q).mp hqg
  let P : Set (D.Lam × (D.BW →₀ ℕ)) :=
    {p | p ∈ effMonomialCone D.Eff ∧ ∃ p' ∈ effMonomialCone D.Eff, p + p' = (ql, qm)}
  have hP : P.Finite := effMonomialCone_pairwise_finite D.hrk D.hEffTop (ql, qm)
  let P0values : Finset D.Lam := hP.toFinset.image Prod.fst
  let DZFinset : Finset D.ZG :=
    P0values.biUnion fun l0 => (D.hpushFin l0).toFinset
  let Decomp : Finset (List (D.Lam × (D.BW →₀ ℕ))) :=
    decompositionLists D.hrk D.hEffTop (ql, qm)
  let chunkListFinset : Finset (List (D.Lam × (D.BW →₀ ℕ))) :=
    Decomp ∪ Decomp.image List.tail
  let maxLen : ℕ := chunkListFinset.sup List.length
  let chunkValueFinset : Finset (D.Lam × (D.BW →₀ ℕ)) :=
    chunkListFinset.biUnion fun cs => cs.toFinset
  let Llow : D.ZG → ℤ := fun dZ => D.rd dZ - qv - (Bm : ℤ)
  let PairOf : D.ZG → Set (D.B × (D.Lam × (D.BW →₀ ℕ))) := fun dZ =>
    {x | x.2 ∈ (chunkValueFinset : Set (D.Lam × (D.BW →₀ ℕ))) ∧
      Llow dZ ≤ D.kOf x.1 ∧ D.kOf x.1 ≤ (Bm : ℤ) ∧
      ∃ d : D.DW, D.coord d = x.2.1 ∧ D.a x.1 d x.2.2 ≠ 0}
  have hPairFinite : ∀ dZ : D.ZG, (PairOf dZ).Finite := by
    intro dZ
    have hletters : ∀ c : D.Lam × (D.BW →₀ ℕ),
        {b : D.B | Llow dZ ≤ D.kOf b ∧ D.kOf b ≤ (Bm : ℤ) ∧
          ∃ d : D.DW, D.coord d = c.1 ∧ D.a b d c.2 ≠ 0}.Finite := by
      intro c
      let Fib : Finset D.DW := (D.hfincoord c.1).toFinset
      let Kfin : Finset ℤ := (Set.finite_Icc (Llow dZ) (Bm : ℤ)).toFinset
      let F : Finset D.B := Fib.biUnion fun d => Kfin.biUnion fun k =>
        (D.hkfin d c.2 k).toFinset
      refine (F.finite_toSet).subset ?_
      rintro b ⟨hL, hU, d, hd, hab⟩
      simp only [Set.mem_ofPred_eq, Finset.mem_coe] at *
      refine Finset.mem_biUnion.mpr ⟨d, ?_, ?_⟩
      · exact (Set.Finite.mem_toFinset (D.hfincoord c.1)).mpr hd
      · refine Finset.mem_biUnion.mpr ⟨D.kOf b, ?_, ?_⟩
        · exact (Set.Finite.mem_toFinset (Set.finite_Icc (Llow dZ) (Bm : ℤ))).mpr ⟨hL, hU⟩
        · exact (Set.Finite.mem_toFinset (D.hkfin d c.2 (D.kOf b))).mpr ⟨rfl, hab⟩
    let PFinset : Finset (D.B × (D.Lam × (D.BW →₀ ℕ))) :=
      chunkValueFinset.biUnion fun c => (hletters c).toFinset.image fun b => (b, c)
    refine (PFinset.finite_toSet).subset ?_
    rintro ⟨b, c⟩ ⟨hc, hL, hU, hex⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe] at hc ⊢
    refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
    exact Finset.mem_image.mpr ⟨b, (Set.Finite.mem_toFinset (hletters c)).mpr ⟨hL, hU, hex⟩, rfl⟩
  let CandOf : D.ZG → Set ((D.ZG × ℤ) × (D.B →₀ ℕ)) := fun dZ =>
    (fun l : List (D.B × (D.Lam × (D.BW →₀ ℕ))) =>
      let bs := l.map Prod.fst
      (((dZ, qv - D.rd dZ + (bs.map D.kOf).sum),
        Multiset.toFinsupp (bs : Multiset D.B)))) ''
      {l | l.length ≤ maxLen ∧ ∀ x ∈ l, x ∈ PairOf dZ}
  have hCandFinite : ∀ dZ : D.ZG, (CandOf dZ).Finite := by
    intro dZ
    have hlists : {l : List (D.B × (D.Lam × (D.BW →₀ ℕ))) |
        l.length ≤ maxLen ∧ ∀ x ∈ l, x ∈ PairOf dZ}.Finite :=
      finite_lists_bounded (PairOf dZ) (hPairFinite dZ) maxLen
    exact hlists.image _
  have hAllFinite : (⋃ dZ ∈ (DZFinset : Set D.ZG), CandOf dZ).Finite :=
    DZFinset.finite_toSet.biUnion (fun dZ _ => hCandFinite dZ)
  refine hAllFinite.subset ?_
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  obtain ⟨hpK, hpgood, hker⟩ := hp
  rcases p with ⟨⟨dZ, x⟩, e⟩
  have hND : ∀ z ∈ ndCone (DZc := D.DZc),
      {fs : List ((D.ZG × ℤ) × (D.B →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ ndCone (DZc := D.DZc) ∧ y ≠ 0) ∧ fs.sum = z}.Finite :=
    fun z hz => ndCone_finite_lists D.hDZrk D.hDZTop z hz
  have hKnd : ((dZ, x), e) ∈ ndCone (DZc := D.DZc) :=
    (familyTwist_mem_K D.labelDegree (ndCone (DZc := D.DZc)) hND ((dZ, x), e)).mp hpK
  obtain ⟨hdZc, hx0⟩ := (mem_ndCone (DZc := D.DZc)).mp hKnd
  have hgoodE : ∀ b, Odd (D.labelDegree b) → e b ≤ 1 :=
    (familyTwist_good D.labelDegree (ndCone (DZc := D.DZc)) hND ((dZ, x), e)).mp hpgood
  obtain ⟨hcond, hkappa⟩ := D.kernelCoeff_ne_zero_imp hker
  have hcond' : qv = D.rd dZ + x - e.sum (fun b n => (n : ℤ) * D.kOf b) := hcond
  have hkappa' : D.kappa dZ e (ql, qm) ≠ 0 := hkappa
  obtain ⟨ls, hml, hcl, hsum, hpushEff⟩ := D.kappa_ne_zero_exists dZ e (ql, qm) hkappa'
  let bs : List D.B := ls.map Prod.fst
  let cs : List (D.Lam × (D.BW →₀ ℕ)) := ls.map Prod.snd
  have hsum_full : (D.push dZ, (0 : D.BW →₀ ℕ)) + cs.sum = (ql, qm) := by
    simpa [cs] using hsum
  have hcs_cone : ∀ y ∈ cs, y ∈ effMonomialCone D.Eff := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (hcl z hz).1
  have hcs_nonzero : ∀ y ∈ cs, y ≠ 0 := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨hcone, d, hd, hab⟩ := hcl z hz
    intro hzero
    have hcoord0 : D.coord d = 0 := by rw [hd, hzero]; rfl
    have hd0 : d = 0 := D.hcoordInj d hcoord0
    have hm0 : z.2.2 = 0 := by rw [hzero]; rfl
    apply hab
    rw [hd0, hm0]
    exact D.ha00 z.1
  have hp0cone : (D.push dZ, (0 : D.BW →₀ ℕ)) ∈ effMonomialCone D.Eff :=
    mem_effMonomialCone.mpr hpushEff
  have hp0P : (D.push dZ, (0 : D.BW →₀ ℕ)) ∈ P := by
    refine ⟨hp0cone, cs.sum, sum_mem_effMonomialCone hcs_cone, hsum_full⟩
  have hdZmem : dZ ∈ DZFinset := by
    have hpushP0 : D.push dZ ∈ P0values := by
      apply Finset.mem_image.mpr
      exact ⟨(D.push dZ, (0 : D.BW →₀ ℕ)), (Set.Finite.mem_toFinset hP).mpr hp0P, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨D.push dZ, hpushP0, ?_⟩
    exact (Set.Finite.mem_toFinset (D.hpushFin (D.push dZ))).mpr ⟨hdZc, rfl⟩
  have hcs_mem_chunk : cs ∈ chunkListFinset := by
    by_cases hp0zero : (D.push dZ, (0 : D.BW →₀ ℕ)) = 0
    · change cs ∈ Decomp ∪ Finset.image List.tail Decomp
      rw [Finset.mem_union]
      left
      rw [mem_decompositionLists]
      refine ⟨fun y hy => ⟨hcs_cone y hy, hcs_nonzero y hy⟩, ?_⟩
      have hsum_cs : cs.sum = (ql, qm) := by
        have h' := hsum_full
        rw [hp0zero, zero_add] at h'
        exact h'
      exact hsum_cs
    · change cs ∈ Decomp ∪ Finset.image List.tail Decomp
      rw [Finset.mem_union]
      right
      refine Finset.mem_image.mpr ⟨(D.push dZ, (0 : D.BW →₀ ℕ)) :: cs, ?_, ?_⟩
      · rw [mem_decompositionLists]
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hycs
          · exact ⟨hp0cone, hp0zero⟩
          · exact ⟨hcs_cone y hycs, hcs_nonzero y hycs⟩
        · simpa [cs, List.sum_cons] using hsum_full
      · rfl
  have hlen_ls : ls.length ≤ maxLen := by
    have hlen_eq : ls.length = cs.length := by simp [cs]
    rw [hlen_eq]
    have hsup := Finset.le_sup (f := List.length) hcs_mem_chunk
    exact hsup
  have hfull_cone : ∀ y ∈ (D.push dZ, (0 : D.BW →₀ ℕ)) :: cs,
      y ∈ effMonomialCone D.Eff := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hycs
    · exact hp0cone
    · exact hcs_cone y hycs
  have hsum_cons : ((D.push dZ, (0 : D.BW →₀ ℕ)) :: cs).sum = (ql, qm) := by
    simpa [List.sum_cons] using hsum_full
  have hfull_cone_bound : ∀ y ∈ (D.push dZ, (0 : D.BW →₀ ℕ)) :: cs,
      bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y ≤ bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (ql, qm) := by
    intro y hy
    have h := bound_le_of_mem (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin) hfull_cone hy
    rwa [hsum_cons] at h
  have hk_upper : ∀ x ∈ ls, D.kOf x.1 ≤ (Bm : ℤ) := by
    intro x hx
    obtain ⟨hcone, d, hd, hab⟩ := hcl x hx
    have hb := kOf_le_bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin)
      (hcoordEff := D.hcoordEff) (hcoordInj := D.hcoordInj) (ha00 := D.ha00) hab
    rw [hd] at hb
    have hmem : x.2 ∈ (D.push dZ, (0 : D.BW →₀ ℕ)) :: cs := by
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have hle := hfull_cone_bound x.2 hmem
    have hBm_eq : bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (ql, qm) = Bm := rfl
    rw [hBm_eq] at hle
    exact le_trans hb (by exact_mod_cast hle)
  have hbound_cs_sum : (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)).sum ≤ (Bm : ℤ) := by
    have hcsumcone : cs.sum ∈ effMonomialCone D.Eff := sum_mem_effMonomialCone hcs_cone
    have hsup := bound_superadditive (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin hp0cone hcsumcone
    rw [hsum_full] at hsup
    have hBm_eq : bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (ql, qm) = Bm := rfl
    rw [hBm_eq] at hsup
    have hbound_cs : bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin cs.sum ≤ Bm := by omega
    have hle_nat := bound_list_le (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin) cs hcs_cone
    have hle_nat' : (cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum ≤ Bm := le_trans hle_nat hbound_cs
    have hcast : (((cs.map fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c).sum : ℕ) : ℤ) ≤ (Bm : ℤ) := by
      exact_mod_cast hle_nat'
    rwa [← List.sum_map_cast_int cs (fun c => bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c)] at hcast
  have hk_le_bound_ls : ∀ y ∈ ls,
      D.kOf y.1 ≤ (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y.2 : ℤ) := by
    intro y hy
    obtain ⟨hcone, d, hd, hab⟩ := hcl y hy
    have hb := kOf_le_bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      (hrk := D.hrk) (hEffTop := D.hEffTop) (hk := D.hk)
      (hfincoord := D.hfincoord) (hfinpush := D.hpushFin)
      (hcoordEff := D.hcoordEff) (hcoordInj := D.hcoordInj) (ha00 := D.ha00) hab
    rwa [hd] at hb
  have hS_ls : e.sum (fun b n => (n : ℤ) * D.kOf b) =
      (ls.map fun y => D.kOf y.1).sum := by
    have hbs_eq : (bs.map D.kOf).sum = (ls.map fun y => D.kOf y.1).sum := by
      dsimp only [bs]
      rw [List.map_map]
      rfl
    have h := sum_map_of_toMultiset_eq_int bs e D.kOf (by dsimp only [bs]; exact hml)
    rw [hbs_eq] at h
    exact h.symm
  have hS_ge : D.rd dZ - qv ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) := by
    have hx0z : (0 : ℤ) ≤ x := hx0
    linarith
  have hk_lower : ∀ x ∈ ls, Llow dZ ≤ D.kOf x.1 := by
    intro x hx
    have hg_nonneg : ∀ y ∈ ls, 0 ≤ (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y.2 : ℤ) := fun y _ => Int.natCast_nonneg _
    have hle := List.sum_map_le_add_sum_map hk_le_bound_ls hg_nonneg hx
    have hbound_sum_ls : (ls.map fun y => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y.2 : ℤ)).sum ≤ (Bm : ℤ) := by
      have hcs_eq : (cs.map fun c => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin c : ℤ)).sum =
          (ls.map fun y => (bound (a := D.a) (kOf := D.kOf) (rd := D.rd) D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin y.2 : ℤ)).sum := by
        dsimp only [cs]
        rw [List.map_map]
        rfl
      rwa [hcs_eq] at hbound_cs_sum
    have hlow_def : Llow dZ = D.rd dZ - qv - (Bm : ℤ) := rfl
    rw [hlow_def]
    rw [hS_ls] at hS_ge
    linarith
  have hpairs_mem : ∀ x ∈ ls, x ∈ PairOf dZ := by
    intro x hx
    have hc_val : x.2 ∈ chunkValueFinset := by
      apply Finset.mem_biUnion.mpr
      refine ⟨cs, hcs_mem_chunk, ?_⟩
      simp only [List.mem_toFinset]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨hcone, d, hd, hab⟩ := hcl x hx
    exact ⟨by simpa using hc_val, hk_lower x hx, hk_upper x hx, d, hd, hab⟩
  have he_eq : e = Multiset.toFinsupp (bs : Multiset D.B) := by
    have hs : Finsupp.toMultiset e = (bs : Multiset D.B) := by
      simpa [bs] using hml.symm
    exact (Finsupp.toMultiset_eq_iff (f := e) (s := (bs : Multiset D.B))).mp hs
  have hx_eq : x = qv - D.rd dZ + (bs.map D.kOf).sum := by
    have hsumE : e.sum (fun b n => (n : ℤ) * D.kOf b) = (bs.map D.kOf).sum :=
      (sum_map_of_toMultiset_eq_int bs e D.kOf (by simpa [bs] using hml)).symm
    linarith
  have hp_in_Cand : ((dZ, x), e) ∈ CandOf dZ := by
    refine ⟨ls, ⟨hlen_ls, hpairs_mem⟩, ?_⟩
    dsimp only [bs]
    exact Prod.ext (Prod.ext rfl hx_eq.symm) he_eq.symm
  exact Set.mem_biUnion hdZmem hp_in_Cand

/-- The coefficient of a pushed center class, when the representation is good. -/
theorem pushSeries_coeff_of_good (dZ : D.ZG) (hdZ : dZ ∈ D.DZc)
    (s : D.Lam × (D.BW →₀ ℕ)) (hg : D.inputTwist.good s) :
    (D.pushSeries dZ).coeff s = if s = (D.push dZ, 0) then 1 else 0 := by
  rw [D.pushSeries_coeff]
  by_cases hK : s ∈ D.inputTwist.K
  · rw [if_pos ⟨hK, hg⟩]
  · have hne : s ≠ (D.push dZ, 0) := by
      intro h
      apply hK
      rw [h]
      exact (D.inputTwist_mem (D.push dZ, (0 : D.BW →₀ ℕ))).mpr
        (mem_effMonomialCone.mpr (D.hpushEff dZ hdZ))
    rw [if_neg (fun h : s ∈ D.inputTwist.K ∧ D.inputTwist.good s => hK h.1), if_neg hne]

/-- The monomials at pushed effective classes multiply to the monomial at the sum. -/
theorem pushSeries_mul (dZ₁ dZ₂ : D.ZG) (hdZ₁ : dZ₁ ∈ D.DZc) (hdZ₂ : dZ₂ ∈ D.DZc) :
    D.pushSeries dZ₁ * D.pushSeries dZ₂ = D.pushSeries (dZ₁ + dZ₂) := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_mul _ _ ⟨hK, hg⟩]
  rw [D.pushSeries_coeff_of_good (dZ₁ + dZ₂) (D.DZc.add_mem hdZ₁ hdZ₂) s hg]
  have hgood0 : ∀ dZ : D.ZG, D.inputTwist.good (D.push dZ, (0 : D.BW →₀ ℕ)) := by
    intro dZ
    rw [D.inputTwist_good]
    intro j _; simp
  have hmem1 : (D.push dZ₁, (0 : D.BW →₀ ℕ)) ∈ D.inputTwist.K :=
    (D.inputTwist_mem _).mpr (mem_effMonomialCone.mpr (D.hpushEff dZ₁ hdZ₁))
  have hmem2 : (D.push dZ₂, (0 : D.BW →₀ ℕ)) ∈ D.inputTwist.K :=
    (D.inputTwist_mem _).mpr (mem_effMonomialCone.mpr (D.hpushEff dZ₂ hdZ₂))
  by_cases hs : s = (D.push (dZ₁ + dZ₂), (0 : D.BW →₀ ℕ))
  · rw [if_pos hs]
    have hcand : ((D.push dZ₁, (0 : D.BW →₀ ℕ)), (D.push dZ₂, (0 : D.BW →₀ ℕ)))
        ∈ D.inputTwist.anti s := by
      apply (D.inputTwist.mem_anti s _).mpr
      refine ⟨hmem1, hmem2, ?_⟩
      rw [hs]
      simp [map_add]
    rw [Finset.sum_eq_single ((D.push dZ₁, (0 : D.BW →₀ ℕ)), (D.push dZ₂, (0 : D.BW →₀ ℕ)))]
    · have hc1 := D.pushSeries_coeff_of_good dZ₁ hdZ₁ (D.push dZ₁, (0 : D.BW →₀ ℕ))
        (hgood0 dZ₁)
      have hc2 := D.pushSeries_coeff_of_good dZ₂ hdZ₂ (D.push dZ₂, (0 : D.BW →₀ ℕ))
        (hgood0 dZ₂)
      rw [if_pos rfl] at hc1
      rw [if_pos rfl] at hc2
      have hsgn : D.inputTwist.sgn (D.push dZ₁, (0 : D.BW →₀ ℕ))
          (D.push dZ₂, (0 : D.BW →₀ ℕ)) = 1 := by
        rw [D.inputTwist_sgn]
        rw [bulkCrossExp_def]
        simp
      rw [hsgn, hc1, hc2]
      simp
    · intro r hr hne
      obtain ⟨hr1K, hr2K, hrsum⟩ := (D.inputTwist.mem_anti s r).mp hr
      have hr1g : D.inputTwist.good r.1 :=
        D.inputTwist.good_left r.1 r.2 (by rw [hrsum]; exact hg)
      have hr2g : D.inputTwist.good r.2 :=
        TwistSeries.good_right (T := D.inputTwist) (by rw [hrsum]; exact hg)
      by_cases h1 : (D.pushSeries dZ₁).coeff r.1 = 0
      · simp [h1]
      · by_cases h2 : (D.pushSeries dZ₂).coeff r.2 = 0
        · simp [h2]
        · have h1eq : r.1 = (D.push dZ₁, (0 : D.BW →₀ ℕ)) := by
            have hc := D.pushSeries_coeff_of_good dZ₁ hdZ₁ r.1 hr1g
            rw [hc] at h1
            by_contra hne1
            rw [if_neg hne1] at h1
            exact h1 rfl
          have h2eq : r.2 = (D.push dZ₂, (0 : D.BW →₀ ℕ)) := by
            have hc := D.pushSeries_coeff_of_good dZ₂ hdZ₂ r.2 hr2g
            rw [hc] at h2
            by_contra hne2
            rw [if_neg hne2] at h2
            exact h2 rfl
          exact absurd (Prod.ext h1eq h2eq) hne
    · intro hnot
      exact absurd hcand hnot
  · rw [if_neg hs]
    apply Finset.sum_eq_zero
    intro r hr
    obtain ⟨hr1K, hr2K, hrsum⟩ := (D.inputTwist.mem_anti s r).mp hr
    have hr1g : D.inputTwist.good r.1 :=
      D.inputTwist.good_left r.1 r.2 (by rw [hrsum]; exact hg)
    have hr2g : D.inputTwist.good r.2 :=
      TwistSeries.good_right (T := D.inputTwist) (by rw [hrsum]; exact hg)
    by_cases h1 : (D.pushSeries dZ₁).coeff r.1 = 0
    · simp [h1]
    · by_cases h2 : (D.pushSeries dZ₂).coeff r.2 = 0
      · simp [h2]
      · have h1eq : r.1 = (D.push dZ₁, (0 : D.BW →₀ ℕ)) := by
          have hc := D.pushSeries_coeff_of_good dZ₁ hdZ₁ r.1 hr1g
          rw [hc] at h1
          by_contra hne1
          rw [if_neg hne1] at h1
          exact h1 rfl
        have h2eq : r.2 = (D.push dZ₂, (0 : D.BW →₀ ℕ)) := by
          have hc := D.pushSeries_coeff_of_good dZ₂ hdZ₂ r.2 hr2g
          rw [hc] at h2
          by_contra hne2
          rw [if_neg hne2] at h2
          exact h2 rfl
        have hsum' : r.1 + r.2 = (D.push (dZ₁ + dZ₂), (0 : D.BW →₀ ℕ)) := by
          rw [h1eq, h2eq]
          simp [map_add]
        have hs' : s = (D.push (dZ₁ + dZ₂), (0 : D.BW →₀ ℕ)) := by
          rw [← hrsum]
          exact hsum'
        exact absurd hs' hs

/-- Pushed center classes commute with super monomials in the input ring. -/
theorem pushSeries_superMonomial_comm (dZ : D.ZG) (hdZ : dZ ∈ D.DZc) (e : D.B →₀ ℕ) :
    D.pushSeries dZ * superMonomial D.alpha e =
      superMonomial D.alpha e * D.pushSeries dZ := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [TwistSeries.coeff_mul _ _ ⟨hK, hg⟩, TwistSeries.coeff_mul _ _ ⟨hK, hg⟩]
  rcases s with ⟨l, m⟩
  let back : D.Lam × (D.BW →₀ ℕ) := (l - D.push dZ, m)
  let a : D.Lam × (D.BW →₀ ℕ) := (D.push dZ, (0 : D.BW →₀ ℕ))
  have hgooda : D.inputTwist.good a := by
    rw [D.inputTwist_good]
    dsimp only [a]
    intro j _; simp
  have hmem_a : a ∈ D.inputTwist.K :=
    (D.inputTwist_mem a).mpr (mem_effMonomialCone.mpr (D.hpushEff dZ hdZ))
  have hL : (∑ r ∈ D.inputTwist.anti (l, m), D.inputTwist.sgn r.1 r.2 *
      (D.pushSeries dZ).coeff r.1 * (superMonomial D.alpha e).coeff r.2) =
      (superMonomial D.alpha e).coeff back := by
    rw [Finset.sum_eq_single (a, back)]
    · have hca : (D.pushSeries dZ).coeff a = 1 := by
        rw [D.pushSeries_coeff_of_good dZ hdZ a hgooda, if_pos rfl]
      have hsgn : D.inputTwist.sgn a back = 1 := by
        rw [D.inputTwist_sgn]
        dsimp only [a]
        rw [bulkCrossExp_def]
        simp
      rw [hsgn, hca]
      simp
    · intro r hr hne
      obtain ⟨hr1K, hr2K, hrsum⟩ := (D.inputTwist.mem_anti (l, m) r).mp hr
      have hr1g : D.inputTwist.good r.1 :=
        D.inputTwist.good_left r.1 r.2 (by rw [hrsum]; exact hg)
      by_cases h1 : (D.pushSeries dZ).coeff r.1 = 0
      · simp [h1]
      · have h1eq : r.1 = a := by
          have hc := D.pushSeries_coeff_of_good dZ hdZ r.1 hr1g
          rw [hc] at h1
          by_contra hne1
          rw [if_neg hne1] at h1
          exact h1 rfl
        have hr2eq : r.2 = back := by
          have hsum_eq : r.1 + r.2 = (l, m) := hrsum
          rw [h1eq] at hsum_eq
          have hfst : D.push dZ + r.2.1 = l := congrArg Prod.fst hsum_eq
          have hsnd : (0 : D.BW →₀ ℕ) + r.2.2 = m := congrArg Prod.snd hsum_eq
          have hfst' : r.2.1 = l - D.push dZ := by
            rw [← hfst, add_sub_cancel_left]
          have hsnd' : r.2.2 = m := by simpa using hsnd
          exact Prod.ext hfst' hsnd'
        exact absurd (Prod.ext h1eq hr2eq) hne
    · intro hnot
      have hback_notK : back ∉ D.inputTwist.K := by
        intro hbackK
        apply hnot
        apply (D.inputTwist.mem_anti (l, m) _).mpr
        refine ⟨hmem_a, hbackK, ?_⟩
        refine Prod.ext ?_ ?_
        · show D.push dZ + (l - D.push dZ) = l
          abel
        · show (0 : D.BW →₀ ℕ) + m = m
          exact zero_add m
      have h0 : (superMonomial D.alpha e).coeff back = 0 :=
        (superMonomial D.alpha e).coeff_eq_zero back (fun h => hback_notK h.1)
      simp [h0]
  have hR : (∑ r ∈ D.inputTwist.anti (l, m), D.inputTwist.sgn r.1 r.2 *
      (superMonomial D.alpha e).coeff r.1 * (D.pushSeries dZ).coeff r.2) =
      (superMonomial D.alpha e).coeff back := by
    rw [Finset.sum_eq_single (back, a)]
    · have hca : (D.pushSeries dZ).coeff a = 1 := by
        rw [D.pushSeries_coeff_of_good dZ hdZ a hgooda, if_pos rfl]
      have hsgn : D.inputTwist.sgn back a = 1 := by
        rw [D.inputTwist_sgn]
        dsimp only [a]
        rw [bulkCrossExp_def]
        simp
      rw [hsgn, hca]
      simp
    · intro r hr hne
      obtain ⟨hr1K, hr2K, hrsum⟩ := (D.inputTwist.mem_anti (l, m) r).mp hr
      have hr2g : D.inputTwist.good r.2 :=
        TwistSeries.good_right (T := D.inputTwist) (by rw [hrsum]; exact hg)
      by_cases h2 : (D.pushSeries dZ).coeff r.2 = 0
      · simp [h2]
      · have h2eq : r.2 = a := by
          have hc := D.pushSeries_coeff_of_good dZ hdZ r.2 hr2g
          rw [hc] at h2
          by_contra hne2
          rw [if_neg hne2] at h2
          exact h2 rfl
        have hr1eq : r.1 = back := by
          have hsum_eq : r.1 + r.2 = (l, m) := hrsum
          rw [h2eq] at hsum_eq
          have hfst : r.1.1 + D.push dZ = l := congrArg Prod.fst hsum_eq
          have hsnd : r.1.2 + (0 : D.BW →₀ ℕ) = m := congrArg Prod.snd hsum_eq
          have hfst' : r.1.1 = l - D.push dZ := eq_sub_iff_add_eq.mpr hfst
          have hsnd' : r.1.2 = m := by simpa using hsnd
          exact Prod.ext hfst' hsnd'
        exact absurd (Prod.ext hr1eq h2eq) hne
    · intro hnot
      have hback_notK : back ∉ D.inputTwist.K := by
        intro hbackK
        apply hnot
        apply (D.inputTwist.mem_anti (l, m) _).mpr
        refine ⟨hbackK, hmem_a, ?_⟩
        exact Prod.ext (sub_add_cancel l (D.push dZ)) (add_zero m)
      have h0 : (superMonomial D.alpha e).coeff back = 0 :=
        (superMonomial D.alpha e).coeff_eq_zero back (fun h => hback_notK h.1)
      simp [h0]
  rw [hL, hR]

/-- The signed product of two super monomials in the input letters. -/
theorem superMonomial_alpha_mul (e₁ e₂ : D.B →₀ ℕ) :
    superMonomial D.alpha e₁ * superMonomial D.alpha e₂ =
      ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) •
        superMonomial D.alpha (e₁ + e₂) :=
  superMonomial_mul D.labelDegree D.alpha D.alpha_supercomm e₁ e₂

/-- The coefficient `kappa` multiplies by the signed convolution in the input ring. -/
theorem kappa_mul (dZ₁ dZ₂ : D.ZG) (hdZ₁ : dZ₁ ∈ D.DZc) (hdZ₂ : dZ₂ ∈ D.DZc)
    (e₁ e₂ : D.B →₀ ℕ) (p : D.Lam × (D.BW →₀ ℕ))
    (hpK : p ∈ D.inputTwist.K) (hpg : D.inputTwist.good p) :
    D.kappa (dZ₁ + dZ₂) (e₁ + e₂) p =
      ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) *
        ∑ r ∈ D.inputTwist.anti p, D.inputTwist.sgn r.1 r.2 *
          D.kappa dZ₁ e₁ r.1 * D.kappa dZ₂ e₂ r.2 := by
  have hprod : (D.pushSeries dZ₁ * superMonomial D.alpha e₁) *
      (D.pushSeries dZ₂ * superMonomial D.alpha e₂) =
      ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) •
        (D.pushSeries (dZ₁ + dZ₂) * superMonomial D.alpha (e₁ + e₂)) := by
    have hcomm : superMonomial D.alpha e₁ * D.pushSeries dZ₂ =
        D.pushSeries dZ₂ * superMonomial D.alpha e₁ :=
      (D.pushSeries_superMonomial_comm dZ₂ hdZ₂ e₁).symm
    calc
      (D.pushSeries dZ₁ * superMonomial D.alpha e₁) *
          (D.pushSeries dZ₂ * superMonomial D.alpha e₂)
          = (D.pushSeries dZ₁ * D.pushSeries dZ₂) *
              (superMonomial D.alpha e₁ * superMonomial D.alpha e₂) := by
            calc
              (D.pushSeries dZ₁ * superMonomial D.alpha e₁) *
                  (D.pushSeries dZ₂ * superMonomial D.alpha e₂)
                  = D.pushSeries dZ₁ * (superMonomial D.alpha e₁ *
                      (D.pushSeries dZ₂ * superMonomial D.alpha e₂)) := by
                    rw [mul_assoc (D.pushSeries dZ₁) (superMonomial D.alpha e₁)]
              _ = D.pushSeries dZ₁ * ((superMonomial D.alpha e₁ *
                      D.pushSeries dZ₂) * superMonomial D.alpha e₂) := by
                    rw [← mul_assoc (superMonomial D.alpha e₁) (D.pushSeries dZ₂)]
              _ = D.pushSeries dZ₁ * ((D.pushSeries dZ₂ *
                      superMonomial D.alpha e₁) * superMonomial D.alpha e₂) := by
                    rw [hcomm]
              _ = D.pushSeries dZ₁ * (D.pushSeries dZ₂ *
                      (superMonomial D.alpha e₁ * superMonomial D.alpha e₂)) := by
                    rw [mul_assoc (D.pushSeries dZ₂) (superMonomial D.alpha e₁)]
              _ = (D.pushSeries dZ₁ * D.pushSeries dZ₂) *
                      (superMonomial D.alpha e₁ * superMonomial D.alpha e₂) := by
                    rw [← mul_assoc (D.pushSeries dZ₁) (D.pushSeries dZ₂)]
      _ = D.pushSeries (dZ₁ + dZ₂) *
            (superMonomial D.alpha e₁ * superMonomial D.alpha e₂) := by
          rw [D.pushSeries_mul dZ₁ dZ₂ hdZ₁ hdZ₂]
      _ = D.pushSeries (dZ₁ + dZ₂) *
            (((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) •
              superMonomial D.alpha (e₁ + e₂)) := by
          rw [superMonomial_alpha_mul]
      _ = ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) •
            (D.pushSeries (dZ₁ + dZ₂) * superMonomial D.alpha (e₁ + e₂)) := by
          rw [mul_smul_comm]
  have h1 : ((D.pushSeries dZ₁ * superMonomial D.alpha e₁) *
      (D.pushSeries dZ₂ * superMonomial D.alpha e₂)).coeff p =
      ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) *
        D.kappa (dZ₁ + dZ₂) (e₁ + e₂) p := by
    have h := congrArg (fun f : TwistSeries D.inputTwist => f.coeff p) hprod
    rw [TwistSeries.coeff_smul] at h
    exact h
  have h2 : ((D.pushSeries dZ₁ * superMonomial D.alpha e₁) *
      (D.pushSeries dZ₂ * superMonomial D.alpha e₂)).coeff p =
      ∑ r ∈ D.inputTwist.anti p, D.inputTwist.sgn r.1 r.2 *
        D.kappa dZ₁ e₁ r.1 * D.kappa dZ₂ e₂ r.2 := by
    rw [TwistSeries.coeff_mul _ _ ⟨hpK, hpg⟩]
    rfl
  have hsum : (∑ r ∈ D.inputTwist.anti p, D.inputTwist.sgn r.1 r.2 *
      D.kappa dZ₁ e₁ r.1 * D.kappa dZ₂ e₂ r.2) =
      ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) *
        D.kappa (dZ₁ + dZ₂) (e₁ + e₂) p := by
    rw [← h2, h1]
  have hc2 : ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) *
      ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) = 1 := by
    rw [← pow_add]
    have h2n : bulkCrossExp D.labelDegree e₁ e₂ + bulkCrossExp D.labelDegree e₁ e₂ =
        2 * bulkCrossExp D.labelDegree e₁ e₂ := by omega
    rw [h2n, pow_mul]
    norm_num
  calc
    D.kappa (dZ₁ + dZ₂) (e₁ + e₂) p =
        ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) *
          (((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) *
            D.kappa (dZ₁ + dZ₂) (e₁ + e₂) p) := by
      rw [← mul_assoc, hc2, one_mul]
    _ = ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) *
          (∑ r ∈ D.inputTwist.anti p, D.inputTwist.sgn r.1 r.2 *
            D.kappa dZ₁ e₁ r.1 * D.kappa dZ₂ e₂ r.2) := by rw [hsum]

/-- The finite source column of a target exponent. -/
noncomputable def src (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    Finset ((D.ZG × ℤ) × (D.B →₀ ℕ)) :=
  if hq : q ∈ D.targetTwist.K ∧ D.targetTwist.good q then
    (D.sourceSet_finite hq.1 hq.2).toFinset
  else ∅

theorem mem_src_iff {q : (D.Lam × ℤ) × (D.BW →₀ ℕ)}
    (hq : q ∈ D.targetTwist.K ∧ D.targetTwist.good q)
    {p : (D.ZG × ℤ) × (D.B →₀ ℕ)} :
    p ∈ D.src q ↔ p ∈ D.sourceTwist.K ∧ D.sourceTwist.good p ∧
      D.kernelCoeff p q ≠ 0 := by
  classical
  rw [src, dif_pos hq]
  exact Set.Finite.mem_toFinset (D.sourceSet_finite hq.1 hq.2)

theorem kernelCoeff_zero_eq (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    D.kernelCoeff (((0 : D.ZG), (0 : ℤ)), (0 : D.B →₀ ℕ)) q =
      if q = 0 then 1 else 0 := by
  rw [kernelCoeff]
  simp only [map_zero, zero_add, sub_zero, Finsupp.sum_zero_index]
  have hk := D.kappa_zero_e 0 D.DZc.zero_mem
  by_cases hqv : q.1.2 = 0
  · rw [if_pos hqv]
    have hkq := hk (q.1.1, q.2)
    simp only [map_zero] at hkq
    rw [hkq]
    by_cases hq : q = 0
    · subst hq
      simp
    · rw [if_neg hq]
      have hne : (q.1.1, q.2) ≠ ((0 : D.Lam), (0 : D.BW →₀ ℕ)) := by
        intro heq
        apply hq
        rcases q with ⟨⟨ql, qv⟩, qm⟩
        simp only [Prod.mk.injEq] at heq hqv ⊢
        exact Prod.ext (Prod.ext heq.1 hqv) heq.2
      rw [if_neg hne]
  · rw [if_neg hqv]
    by_cases hq : q = 0
    · subst hq
      simp at hqv
    · rw [if_neg hq]

/-- The matrix entries of the substitution kernel multiply by the signed convolutions. -/
theorem kernelCoeff_add (p₁ p₂ : (D.ZG × ℤ) × (D.B →₀ ℕ))
    (q : (D.Lam × ℤ) × (D.BW →₀ ℕ))
    (hp₁K : p₁ ∈ D.sourceTwist.K) (hp₂K : p₂ ∈ D.sourceTwist.K)
    (hp₁g : D.sourceTwist.good p₁) (hp₂g : D.sourceTwist.good p₂)
    (hqK : q ∈ D.targetTwist.K) (hqg : D.targetTwist.good q) :
    (∑ r ∈ D.targetTwist.anti q, D.targetTwist.sgn r.1 r.2 *
        D.kernelCoeff p₁ r.1 * D.kernelCoeff p₂ r.2) =
      if D.sourceTwist.good (p₁ + p₂) then D.sourceTwist.sgn p₁ p₂ *
        D.kernelCoeff (p₁ + p₂) q else 0 := by
  classical
  rcases p₁ with ⟨⟨dZ₁, x₁⟩, e₁⟩
  rcases p₂ with ⟨⟨dZ₂, x₂⟩, e₂⟩
  rcases q with ⟨⟨l, y⟩, m⟩
  have hp₁ := (mem_ndCone (DZc := D.DZc)).mp ((D.sourceTwist_mem ((dZ₁, x₁), e₁)).mp hp₁K)
  have hp₂ := (mem_ndCone (DZc := D.DZc)).mp ((D.sourceTwist_mem ((dZ₂, x₂), e₂)).mp hp₂K)
  obtain ⟨hdZ₁, hx₁⟩ := hp₁
  obtain ⟨hdZ₂, hx₂⟩ := hp₂
  have hqparts : l ∈ D.Eff ∧ -((bound (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (l, m) : ℤ)) ≤ y := by
    exact (mem_targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
      D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin (p := ((l, y), m))).mp
        ((D.targetTwist_mem ((l, y), m)).mp hqK)
  obtain ⟨hl_eff, hq_lo⟩ := hqparts
  have hqgood : ∀ j, Odd (D.θW j) → m j ≤ 1 := (D.targetTwist_good ((l, y), m)).mp hqg
  have hinputK : (l, m) ∈ D.inputTwist.K :=
    (D.inputTwist_mem (l, m)).mpr (mem_effMonomialCone.mpr hl_eff)
  have hinputgood : D.inputTwist.good (l, m) := (D.inputTwist_good (l, m)).mpr hqgood
  let Y₁ : ℤ := D.rd dZ₁ + x₁ - e₁.sum (fun b n => (n : ℤ) * D.kOf b)
  let Y₂ : ℤ := D.rd dZ₂ + x₂ - e₂.sum (fun b n => (n : ℤ) * D.kOf b)
  have hS_add : (e₁ + e₂).sum (fun b n => (n : ℤ) * D.kOf b) =
      e₁.sum (fun b n => (n : ℤ) * D.kOf b) +
        e₂.sum (fun b n => (n : ℤ) * D.kOf b) := by
    rw [Finsupp.sum_add_index']
    · intro b; simp
    · intro b m₁ m₂; push_cast; ring
  have hY_add : Y₁ + Y₂ = D.rd (dZ₁ + dZ₂) + (x₁ + x₂) -
      (e₁ + e₂).sum (fun b n => (n : ℤ) * D.kOf b) := by
    dsimp only [Y₁, Y₂]
    rw [map_add, hS_add]
    ring
  have hkc1 : ∀ (l₁ : D.Lam) (y₁ : ℤ) (m₁ : D.BW →₀ ℕ),
      D.kernelCoeff ((dZ₁, x₁), e₁) ((l₁, y₁), m₁) =
        if y₁ = Y₁ then D.kappa dZ₁ e₁ (l₁, m₁) else 0 := by
    intro l₁ y₁ m₁
    rw [kernelCoeff]
  have hkc2 : ∀ (l₁ : D.Lam) (y₁ : ℤ) (m₁ : D.BW →₀ ℕ),
      D.kernelCoeff ((dZ₂, x₂), e₂) ((l₁, y₁), m₁) =
        if y₁ = Y₂ then D.kappa dZ₂ e₂ (l₁, m₁) else 0 := by
    intro l₁ y₁ m₁
    rw [kernelCoeff]
  by_cases hcond : y = D.rd (dZ₁ + dZ₂) + (x₁ + x₂) -
      (e₁ + e₂).sum (fun b n => (n : ℤ) * D.kOf b)
  · have hYeq : Y₁ + Y₂ = y := by rw [hY_add, ← hcond]
    let S_in : Finset ((D.Lam × (D.BW →₀ ℕ)) × (D.Lam × (D.BW →₀ ℕ))) :=
      D.inputTwist.anti (l, m)
    let S_tar : Finset (((D.Lam × ℤ) × (D.BW →₀ ℕ)) ×
        ((D.Lam × ℤ) × (D.BW →₀ ℕ))) := D.targetTwist.anti ((l, y), m)
    let f : ((D.Lam × (D.BW →₀ ℕ)) × (D.Lam × (D.BW →₀ ℕ))) → ℂ :=
      fun s => D.inputTwist.sgn s.1 s.2 * D.kappa dZ₁ e₁ s.1 *
        D.kappa dZ₂ e₂ s.2
    let g : (((D.Lam × ℤ) × (D.BW →₀ ℕ)) ×
        ((D.Lam × ℤ) × (D.BW →₀ ℕ))) → ℂ :=
      fun r => D.targetTwist.sgn r.1 r.2 *
        D.kernelCoeff ((dZ₁, x₁), e₁) r.1 *
        D.kernelCoeff ((dZ₂, x₂), e₂) r.2
    let F : ((D.Lam × (D.BW →₀ ℕ)) × (D.Lam × (D.BW →₀ ℕ))) →
        (((D.Lam × ℤ) × (D.BW →₀ ℕ)) × ((D.Lam × ℤ) × (D.BW →₀ ℕ))) :=
      fun s => (((s.1.1, Y₁), s.1.2), ((s.2.1, Y₂), s.2.2))
    let S_in' : Finset ((D.Lam × (D.BW →₀ ℕ)) × (D.Lam × (D.BW →₀ ℕ))) :=
      S_in.filter fun s => D.kappa dZ₁ e₁ s.1 * D.kappa dZ₂ e₂ s.2 ≠ 0
    let T' : Finset (((D.Lam × ℤ) × (D.BW →₀ ℕ)) ×
        ((D.Lam × ℤ) × (D.BW →₀ ℕ))) :=
      S_tar.filter fun r => r.1.1.2 = Y₁ ∧
        D.kappa dZ₁ e₁ (r.1.1.1, r.1.2) * D.kappa dZ₂ e₂ (r.2.1.1, r.2.2) ≠ 0
    have hIn : (∑ s ∈ S_in, f s) = ∑ s ∈ S_in', f s := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro s hsS hnot
      have hprod : D.kappa dZ₁ e₁ s.1 * D.kappa dZ₂ e₂ s.2 = 0 := by
        by_contra hne
        exact hnot (by simp only [S_in', Finset.mem_filter]; exact ⟨hsS, hne⟩)
      change D.inputTwist.sgn s.1 s.2 * D.kappa dZ₁ e₁ s.1 * D.kappa dZ₂ e₂ s.2 = 0
      rw [mul_assoc, hprod, mul_zero]
    have hTar : (∑ r ∈ S_tar, g r) = ∑ r ∈ T', g r := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro r hrS hnot
      obtain ⟨hr1K, hr2K, hrsum⟩ := (D.targetTwist.mem_anti ((l, y), m) r).mp hrS
      rcases r with ⟨⟨⟨l₁, y₁⟩, m₁⟩, ⟨⟨l₂, y₂⟩, m₂⟩⟩
      have hy_sum : y₁ + y₂ = y := by
        have h := congrArg (fun p : (D.Lam × ℤ) × (D.BW →₀ ℕ) => p.1.2) hrsum
        simpa using h
      change D.targetTwist.sgn ((l₁, y₁), m₁) ((l₂, y₂), m₂) *
          D.kernelCoeff ((dZ₁, x₁), e₁) ((l₁, y₁), m₁) *
          D.kernelCoeff ((dZ₂, x₂), e₂) ((l₂, y₂), m₂) = 0
      rw [hkc1 l₁ y₁ m₁, hkc2 l₂ y₂ m₂]
      by_cases hy1 : y₁ = Y₁
      · rw [if_pos hy1]
        have hy2 : y₂ = Y₂ := by linarith
        rw [if_pos hy2]
        have hprod0 : D.kappa dZ₁ e₁ (l₁, m₁) * D.kappa dZ₂ e₂ (l₂, m₂) = 0 := by
          by_contra hne
          apply hnot
          simp only [T', Finset.mem_filter]
          exact ⟨hrS, hy1, hne⟩
        rw [mul_assoc, hprod0, mul_zero]
      · rw [if_neg hy1]
        simp
    have hBij : (∑ s ∈ S_in', f s) = ∑ r ∈ T', g r := by
      refine Finset.sum_bij (fun s hs => F s) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [S_in', Finset.mem_filter] at hs
        obtain ⟨hsS, hprod⟩ := hs
        obtain ⟨hs1K, hs2K, hsum⟩ := (D.inputTwist.mem_anti (l, m) s).mp hsS
        have h1ne : D.kappa dZ₁ e₁ s.1 ≠ 0 := fun h => hprod (by rw [h, zero_mul])
        have h2ne : D.kappa dZ₂ e₂ s.2 ≠ 0 := fun h => hprod (by rw [h, mul_zero])
        have hs1_eff : s.1.1 ∈ D.Eff :=
          mem_effMonomialCone.mp ((D.inputTwist_mem s.1).mp hs1K)
        have hs2_eff : s.2.1 ∈ D.Eff :=
          mem_effMonomialCone.mp ((D.inputTwist_mem s.2).mp hs2K)
        have hs_sum_l : s.1.1 + s.2.1 = l := by
          have h := congrArg (fun p : D.Lam × (D.BW →₀ ℕ) => p.1) hsum
          simpa using h
        have hs_sum_m : s.1.2 + s.2.2 = m := by
          have h := congrArg (fun p : D.Lam × (D.BW →₀ ℕ) => p.2) hsum
          simpa using h
        have hr1K : (((s.1.1, Y₁), s.1.2) ∈ D.targetTwist.K) :=
          (D.targetTwist_mem ((s.1.1, Y₁), s.1.2)).mpr
            ((mem_targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
              D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
              (p := ((s.1.1, Y₁), s.1.2))).mpr ⟨hs1_eff,
                D.le_targetCone_of_kappa dZ₁ hdZ₁ x₁ hx₁ e₁ s.1.1 s.1.2 h1ne⟩)
        have hr2K : (((s.2.1, Y₂), s.2.2) ∈ D.targetTwist.K) :=
          (D.targetTwist_mem ((s.2.1, Y₂), s.2.2)).mpr
            ((mem_targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
              D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
              (p := ((s.2.1, Y₂), s.2.2))).mpr ⟨hs2_eff,
                D.le_targetCone_of_kappa dZ₂ hdZ₂ x₂ hx₂ e₂ s.2.1 s.2.2 h2ne⟩)
        have hsum_target : (((s.1.1, Y₁), s.1.2) + ((s.2.1, Y₂), s.2.2)) =
            ((l, y), m) := by
          apply Prod.ext
          · exact Prod.ext hs_sum_l hYeq
          · exact hs_sum_m
        simp only [T', Finset.mem_filter]
        refine ⟨(D.targetTwist.mem_anti ((l, y), m) _).mpr ⟨hr1K, hr2K, hsum_target⟩, ?_, ?_⟩
        · rfl
        · exact hprod
      · intro s₁ hs₁ s₂ hs₂ heq
        apply Prod.ext
        · apply Prod.ext
          · exact congrArg (fun r => r.1.1.1) heq
          · exact congrArg (fun r => r.1.2) heq
        · apply Prod.ext
          · exact congrArg (fun r => r.2.1.1) heq
          · exact congrArg (fun r => r.2.2) heq
      · intro r hrT
        simp only [T', Finset.mem_filter] at hrT
        obtain ⟨hrS, hy1, hprod⟩ := hrT
        obtain ⟨hr1K, hr2K, hrsum⟩ := (D.targetTwist.mem_anti ((l, y), m) r).mp hrS
        rcases r with ⟨⟨⟨l₁, y₁⟩, m₁⟩, ⟨⟨l₂, y₂⟩, m₂⟩⟩
        have hl_sum : l₁ + l₂ = l := by
          have h := congrArg (fun p : (D.Lam × ℤ) × (D.BW →₀ ℕ) => p.1.1) hrsum
          simpa using h
        have hy_sum : y₁ + y₂ = y := by
          have h := congrArg (fun p : (D.Lam × ℤ) × (D.BW →₀ ℕ) => p.1.2) hrsum
          simpa using h
        have hm_sum : m₁ + m₂ = m := by
          have h := congrArg (fun p : (D.Lam × ℤ) × (D.BW →₀ ℕ) => p.2) hrsum
          simpa using h
        have hr1_eff : l₁ ∈ D.Eff :=
          ((mem_targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
            D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
            (p := ((l₁, y₁), m₁))).mp
              ((D.targetTwist_mem ((l₁, y₁), m₁)).mp hr1K)).1
        have hr2_eff : l₂ ∈ D.Eff :=
          ((mem_targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
            D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin
            (p := ((l₂, y₂), m₂))).mp
              ((D.targetTwist_mem ((l₂, y₂), m₂)).mp hr2K)).1
        have hy2 : y₂ = Y₂ := by linarith
        refine ⟨((l₁, m₁), (l₂, m₂)), ?_, ?_⟩
        · simp only [S_in', Finset.mem_filter]
          refine ⟨?_, hprod⟩
          apply (D.inputTwist.mem_anti (l, m) _).mpr
          refine ⟨(D.inputTwist_mem _).mpr (mem_effMonomialCone.mpr hr1_eff),
            (D.inputTwist_mem _).mpr (mem_effMonomialCone.mpr hr2_eff), ?_⟩
          exact Prod.ext hl_sum hm_sum
        · change (((l₁, Y₁), m₁), ((l₂, Y₂), m₂)) = (((l₁, y₁), m₁), ((l₂, y₂), m₂))
          exact Prod.ext (Prod.ext (Prod.ext rfl hy1.symm) rfl)
            (Prod.ext (Prod.ext rfl hy2.symm) rfl)
      · intro s hs
        simp only [S_in', Finset.mem_filter] at hs
        obtain ⟨hsS, hprod⟩ := hs
        have h1ne : D.kappa dZ₁ e₁ s.1 ≠ 0 := fun h => hprod (by rw [h, zero_mul])
        have h2ne : D.kappa dZ₂ e₂ s.2 ≠ 0 := fun h => hprod (by rw [h, mul_zero])
        have hk1 : D.kernelCoeff ((dZ₁, x₁), e₁) ((s.1.1, Y₁), s.1.2) =
            D.kappa dZ₁ e₁ s.1 := by
          rw [hkc1 s.1.1 Y₁ s.1.2, if_pos rfl]
        have hk2 : D.kernelCoeff ((dZ₂, x₂), e₂) ((s.2.1, Y₂), s.2.2) =
            D.kappa dZ₂ e₂ s.2 := by
          rw [hkc2 s.2.1 Y₂ s.2.2, if_pos rfl]
        change D.inputTwist.sgn s.1 s.2 * D.kappa dZ₁ e₁ s.1 * D.kappa dZ₂ e₂ s.2 =
          D.targetTwist.sgn ((s.1.1, Y₁), s.1.2) ((s.2.1, Y₂), s.2.2) *
            D.kernelCoeff ((dZ₁, x₁), e₁) ((s.1.1, Y₁), s.1.2) *
            D.kernelCoeff ((dZ₂, x₂), e₂) ((s.2.1, Y₂), s.2.2)
        have hsgn : D.targetTwist.sgn ((s.1.1, Y₁), s.1.2) ((s.2.1, Y₂), s.2.2) =
            D.inputTwist.sgn s.1 s.2 := by
          simp only [D.targetTwist_sgn, D.inputTwist_sgn]
        rw [hsgn, hk1, hk2]
    have hTsum : (∑ r ∈ S_tar, g r) =
        ∑ s ∈ D.inputTwist.anti (l, m), D.inputTwist.sgn s.1 s.2 *
          D.kappa dZ₁ e₁ s.1 * D.kappa dZ₂ e₂ s.2 := by
      rw [hTar, ← hBij, ← hIn]
    change (∑ r ∈ S_tar, g r) =
      if D.sourceTwist.good (((dZ₁, x₁), e₁) + ((dZ₂, x₂), e₂)) then
        D.sourceTwist.sgn ((dZ₁, x₁), e₁) ((dZ₂, x₂), e₂) *
          D.kernelCoeff (((dZ₁, x₁), e₁) + ((dZ₂, x₂), e₂)) ((l, y), m)
      else 0
    rw [hTsum]
    rw [show ((dZ₁, x₁), e₁) + ((dZ₂, x₂), e₂) =
      (((dZ₁ + dZ₂), (x₁ + x₂)), (e₁ + e₂)) from rfl]
    have hksum : D.kernelCoeff (((dZ₁ + dZ₂), (x₁ + x₂)), (e₁ + e₂)) ((l, y), m) =
        D.kappa (dZ₁ + dZ₂) (e₁ + e₂) (l, m) := by
      rw [kernelCoeff, if_pos hcond]
    by_cases hgs : D.sourceTwist.good (((dZ₁ + dZ₂), (x₁ + x₂)), (e₁ + e₂))
    · rw [if_pos hgs, hksum]
      have hk_mul := D.kappa_mul dZ₁ dZ₂ hdZ₁ hdZ₂ e₁ e₂ (l, m) hinputK hinputgood
      have hsgn : D.sourceTwist.sgn ((dZ₁, x₁), e₁) ((dZ₂, x₂), e₂) =
          (-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂ := by
        rw [D.sourceTwist_sgn]
      rw [hsgn, hk_mul]
      have hc2 : ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) *
          ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) = 1 := by
        rw [← pow_add]
        have h2n : bulkCrossExp D.labelDegree e₁ e₂ +
            bulkCrossExp D.labelDegree e₁ e₂ =
            2 * bulkCrossExp D.labelDegree e₁ e₂ := by omega
        rw [h2n, pow_mul]
        norm_num
      rw [← mul_assoc, hc2, one_mul]
    · rw [if_neg hgs]
      have hgs' : ¬ ∀ b, Odd (D.labelDegree b) → (e₁ + e₂) b ≤ 1 := by
        intro h
        exact hgs ((D.sourceTwist_good ((dZ₁ + dZ₂, x₁ + x₂), e₁ + e₂)).mpr h)
      have hex : ∃ b, Odd (D.labelDegree b) ∧ ¬ (e₁ + e₂) b ≤ 1 := by
        by_contra h
        apply hgs'
        intro b hb
        by_contra hle
        exact h ⟨b, hb, hle⟩
      obtain ⟨b, hb, hbgt⟩ := hex
      have hsuper_zero : superMonomial D.alpha (e₁ + e₂) = 0 :=
        superMonomial_eq_zero D.labelDegree D.alpha D.alpha_supercomm (e₁ + e₂) b hb
          (by omega)
      have hkzero : D.kappa (dZ₁ + dZ₂) (e₁ + e₂) (l, m) = 0 := by
        rw [kappa, hsuper_zero, mul_zero]
        rfl
      have hk_mul := D.kappa_mul dZ₁ dZ₂ hdZ₁ hdZ₂ e₁ e₂ (l, m) hinputK hinputgood
      rw [hkzero] at hk_mul
      have hcne : ((-1 : ℂ) ^ bulkCrossExp D.labelDegree e₁ e₂) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have hIsum0 : (∑ s ∈ D.inputTwist.anti (l, m), D.inputTwist.sgn s.1 s.2 *
          D.kappa dZ₁ e₁ s.1 * D.kappa dZ₂ e₂ s.2) = 0 := by
        exact (mul_eq_zero.mp hk_mul.symm).resolve_left hcne
      rw [hIsum0]
  · have hksum_zero : D.kernelCoeff (((dZ₁ + dZ₂), (x₁ + x₂)), (e₁ + e₂)) ((l, y), m) = 0 := by
      rw [kernelCoeff, if_neg (fun hc => hcond hc)]
    change (∑ r ∈ D.targetTwist.anti ((l, y), m), D.targetTwist.sgn r.1 r.2 *
        D.kernelCoeff ((dZ₁, x₁), e₁) r.1 *
        D.kernelCoeff ((dZ₂, x₂), e₂) r.2) =
      if D.sourceTwist.good (((dZ₁, x₁), e₁) + ((dZ₂, x₂), e₂)) then
        D.sourceTwist.sgn ((dZ₁, x₁), e₁) ((dZ₂, x₂), e₂) *
          D.kernelCoeff (((dZ₁, x₁), e₁) + ((dZ₂, x₂), e₂)) ((l, y), m)
      else 0
    rw [show ((dZ₁, x₁), e₁) + ((dZ₂, x₂), e₂) =
      (((dZ₁ + dZ₂), (x₁ + x₂)), (e₁ + e₂)) from rfl, hksum_zero]
    simp only [mul_zero, ite_self]
    apply Finset.sum_eq_zero
    intro r hr
    obtain ⟨hr1K, hr2K, hrsum⟩ := (D.targetTwist.mem_anti ((l, y), m) r).mp hr
    rcases r with ⟨⟨⟨l₁, y₁⟩, m₁⟩, ⟨⟨l₂, y₂⟩, m₂⟩⟩
    have hy_sum : y₁ + y₂ = y := by
      have h := congrArg (fun p : (D.Lam × ℤ) × (D.BW →₀ ℕ) => p.1.2) hrsum
      simpa using h
    change D.targetTwist.sgn ((l₁, y₁), m₁) ((l₂, y₂), m₂) *
        D.kernelCoeff ((dZ₁, x₁), e₁) ((l₁, y₁), m₁) *
        D.kernelCoeff ((dZ₂, x₂), e₂) ((l₂, y₂), m₂) = 0
    rw [hkc1 l₁ y₁ m₁, hkc2 l₂ y₂ m₂]
    by_cases hy1 : y₁ = Y₁
    · rw [if_pos hy1]
      have hy2 : y₂ ≠ Y₂ := by
        intro h2
        apply hcond
        rw [← hy_sum, hy1, h2, hY_add]
      rw [if_neg hy2]
      simp
    · rw [if_neg hy1]
      simp

/-- The substitution kernel from the source ring to the target ring. -/
noncomputable def substitutionKernel : TwistKernel D.sourceTwist D.targetTwist where
  ker := D.kernelCoeff
  src := D.src
  mem_src := by
    intro p q hpK hpg hqK hqg hker
    rw [D.mem_src_iff ⟨hqK, hqg⟩]
    exact ⟨hpK, hpg, hker⟩
  ker_zero := by
    intro q _ _
    rw [show D.kernelCoeff (0 : (D.ZG × ℤ) × (D.B →₀ ℕ)) q =
      D.kernelCoeff (((0 : D.ZG), (0 : ℤ)), (0 : D.B →₀ ℕ)) q from rfl,
      D.kernelCoeff_zero_eq q]
    by_cases hq : q = 0 <;> simp [hq]
  ker_add := by
    intro p₁ p₂ q hp₁K hp₂K hp₁g hp₂g hqK hqg
    exact D.kernelCoeff_add p₁ p₂ q hp₁K hp₂K hp₁g hp₂g hqK hqg

theorem substitutionKernel_hzero {p : (D.ZG × ℤ) × (D.B →₀ ℕ)}
    (hpK : p ∈ D.sourceTwist.K) (hpg : D.sourceTwist.good p)
    (hker : D.kernelCoeff p 0 ≠ 0) : p = 0 := by
  obtain ⟨hcond, hkappa⟩ := D.kernelCoeff_ne_zero_imp hker
  obtain ⟨⟨dZ, x⟩, e⟩ := p
  have hpnd : ((dZ, x), e) ∈ ndCone (DZc := D.DZc) :=
    (familyTwist_mem_K D.labelDegree (ndCone (DZc := D.DZc))
      (fun z hz => ndCone_finite_lists D.hDZrk D.hDZTop z hz) ((dZ, x), e)).mp hpK
  obtain ⟨hdZ, hx⟩ := (mem_ndCone (DZc := D.DZc)).mp hpnd
  have hk0 : D.kappa dZ e (0, 0) ≠ 0 := by
    simpa using hkappa
  obtain ⟨hdZ0, he0⟩ := D.kappa_zero_zero dZ hdZ e hk0
  have hx0 : x = 0 := by
    have hcond' : (0 : ℤ) = x := by
      simpa [hdZ0, he0] using hcond
    omega
  subst hdZ0
  subst he0
  subst hx0
  rfl

theorem substitutionKernel_hwt {p : (D.ZG × ℤ) × (D.B →₀ ℕ)}
    {q : (D.Lam × ℤ) × (D.BW →₀ ℕ)} (hpK : p ∈ D.sourceTwist.K)
    (hker : D.kernelCoeff p q ≠ 0) :
    D.sourceWeight p = D.targetWeight q := by
  classical
  obtain ⟨hcond, hkappa⟩ := D.kernelCoeff_ne_zero_imp hker
  obtain ⟨⟨dZ, x⟩, e⟩ := p
  obtain ⟨⟨l, qv⟩, m⟩ := q
  have hpnd : ((dZ, x), e) ∈ ndCone (DZc := D.DZc) :=
    (familyTwist_mem_K D.labelDegree (ndCone (DZc := D.DZc))
      (fun z hz => ndCone_finite_lists D.hDZrk D.hDZTop z hz) ((dZ, x), e)).mp hpK
  obtain ⟨hdZ, hx⟩ := (mem_ndCone (DZc := D.DZc)).mp hpnd
  obtain ⟨ls, hml, hcl, hsum, hpushEff⟩ := D.kappa_ne_zero_exists dZ e (l, m) hkappa
  let bs : List D.B := ls.map Prod.fst
  let cs : List (D.Lam × (D.BW →₀ ℕ)) := ls.map Prod.snd
  have hml_bs : ((bs : List D.B) : Multiset D.B) = e.toMultiset := by
    simpa [bs] using hml
  have hsum_full : (D.push dZ, (0 : D.BW →₀ ℕ)) + cs.sum = (l, m) := by
    exact hsum
  have hfst_sum : D.push dZ + (cs.map Prod.fst).sum = l := by
    have h := congrArg Prod.fst hsum_full
    have h' : D.push dZ + cs.sum.1 = l := by simpa using h
    let fstHom : D.Lam × (D.BW →₀ ℕ) →+ D.Lam :=
      { toFun := fun p => p.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hmap : (cs.map Prod.fst).sum = cs.sum.1 := by
      have hh := List.sum_map_hom cs (id : D.Lam × (D.BW →₀ ℕ) → D.Lam × (D.BW →₀ ℕ)) fstHom
      simpa [fstHom] using hh
    rw [hmap]
    exact h'
  have hsnd_sum : (cs.map Prod.snd).sum = m := by
    have h := congrArg Prod.snd hsum_full
    have h' : cs.sum.2 = m := by simpa using h
    let sndHom : D.Lam × (D.BW →₀ ℕ) →+ (D.BW →₀ ℕ) :=
      { toFun := fun p => p.2, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hmap : (cs.map Prod.snd).sum = cs.sum.2 := by
      have hh := List.sum_map_hom cs (id : D.Lam × (D.BW →₀ ℕ) → D.Lam × (D.BW →₀ ℕ)) sndHom
      simpa [sndHom] using hh
    rw [hmap]
    exact h'
  have hsum_wB : (ls.map fun y => D.wB y.1).sum =
      e.sum (fun b n => (n : ℤ) * D.wB b) := by
    have h := sum_map_of_toMultiset_eq_int bs e D.wB hml_bs
    have hbs : (bs.map D.wB).sum = (ls.map fun y => D.wB y.1).sum := by
      dsimp only [bs]
      rw [List.map_map]
      rfl
    rw [hbs] at h
    exact h
  have hsum_kOf : (ls.map fun y => D.kOf y.1).sum =
      e.sum (fun b n => (n : ℤ) * D.kOf b) := by
    have h := sum_map_of_toMultiset_eq_int bs e D.kOf hml_bs
    have hbs : (bs.map D.kOf).sum = (ls.map fun y => D.kOf y.1).sum := by
      dsimp only [bs]
      rw [List.map_map]
      rfl
    rw [hbs] at h
    exact h
  have hsum_comb : (ls.map fun y => D.wB y.1 - 2 * D.kOf y.1).sum =
      (ls.map fun y => D.wB y.1).sum - 2 * (ls.map fun y => D.kOf y.1).sum := by
    have hgeneral : ∀ (α : Type u) (L : List α) (f g : α → ℤ),
        (L.map fun a => f a - 2 * g a).sum = (L.map f).sum - 2 * (L.map g).sum := by
      intro α L f g
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    exact hgeneral (D.B × D.Lam × (D.BW →₀ ℕ)) ls
      (fun y => D.wB y.1) (fun y => D.kOf y.1)
  have hdeg_term : ∀ y ∈ ls,
      D.wB y.1 - 2 * D.kOf y.1 =
        D.degLam y.2.1 + y.2.2.sum (fun j n => (n : ℤ) * D.θW j) := by
    intro y hy
    obtain ⟨hcone, d, hd, hab⟩ := hcl y hy
    have h := D.hdeg y.1 d y.2.2 hab
    rw [hd] at h
    exact h
  have hsum_finsupp : ∀ (L : List (D.BW →₀ ℕ)),
      (L.map fun f => f.sum (fun j n => (n : ℤ) * D.θW j)).sum =
        (L.sum).sum (fun j n => (n : ℤ) * D.θW j) := by
    intro L
    induction L with
    | nil => simp
    | cons f fs ih =>
      rw [List.map_cons, List.sum_cons, ih, List.sum_cons,
        Finsupp.sum_add_index' (h := fun (j : D.BW) (n : ℕ) => (n : ℤ) * D.θW j)
          (fun _ => by simp) (fun _ m₁ m₂ => by push_cast; ring)]
  have hsum_θ : (cs.map fun c => c.2.sum (fun j n => (n : ℤ) * D.θW j)).sum =
      m.sum (fun j n => (n : ℤ) * D.θW j) := by
    have h := hsum_finsupp (cs.map Prod.snd)
    rw [hsnd_sum] at h
    rw [List.map_map] at h
    simpa only [Function.comp_def] using h
  have hdeg_sum : (ls.map fun y => D.wB y.1 - 2 * D.kOf y.1).sum =
      D.degLam ((cs.map Prod.fst).sum) +
        (cs.map fun c => c.2.sum (fun j n => (n : ℤ) * D.θW j)).sum := by
    have hmap : ls.map (fun y => D.wB y.1 - 2 * D.kOf y.1) =
        ls.map (fun y => D.degLam y.2.1 +
          y.2.2.sum (fun j n => (n : ℤ) * D.θW j)) :=
      List.map_congr_left hdeg_term
    rw [hmap, List.sum_map_add]
    have hdeg : (ls.map fun y => D.degLam y.2.1).sum =
        D.degLam ((ls.map fun y => y.2.1).sum) := by
      have hh := List.sum_map_hom ls (fun y => y.2.1) D.degLam
      simpa only [Function.comp_def] using hh
    rw [hdeg]
    have hfst_eq : (ls.map fun y => y.2.1) = cs.map Prod.fst := by
      dsimp only [cs]
      rw [List.map_map]
      rfl
    rw [hfst_eq]
    have hsecond : (ls.map fun y => y.2.2.sum (fun j n => (n : ℤ) * D.θW j)) =
        (cs.map fun c => c.2.sum (fun j n => (n : ℤ) * D.θW j)) := by
      dsimp only [cs]
      rw [List.map_map]
      rfl
    rw [hsecond]
  have hsum_wB_eq : e.sum (fun b n => (n : ℤ) * D.wB b) =
      2 * e.sum (fun b n => (n : ℤ) * D.kOf b) +
        D.degLam ((cs.map Prod.fst).sum) +
          m.sum (fun j n => (n : ℤ) * D.θW j) := by
    have h := hdeg_sum
    rw [hsum_comb, hsum_wB, hsum_kOf, hsum_θ] at h
    linarith
  have hdegLam_l : D.degLam l =
      D.degLam (D.push dZ) + D.degLam ((cs.map Prod.fst).sum) := by
    rw [← hfst_sum, map_add]
  change D.wtZ dZ - 2 * x + e.sum (fun b n => (n : ℤ) * D.wB b) =
    D.degLam l - 2 * qv + m.sum (fun j n => (n : ℤ) * D.θW j)
  have hcond' : qv = D.rd dZ + x - e.sum (fun b n => (n : ℤ) * D.kOf b) := hcond
  rw [hdegLam_l, hcond', hsum_wB_eq]
  have hwtZ' := D.hwtZ dZ hdZ
  linarith

theorem substitutionKernel_hev (dZ : D.ZG) (hdZ : dZ ∈ D.DZc) (χ : ℂ) :
    D.substitutionKernel.hom
      (novikovSeries D.labelDegree (ndCone (DZc := D.DZc))
        (fun x hx => ndCone_finite_lists D.hDZrk D.hDZTop x hx)
        (fun y : D.ZG => (y, (0 : ℤ))) (fun _ => χ) dZ)
    = novikovSeries D.θW
        (targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
          D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin)
        (fun x hx => targetCone_finite_lists (a := D.a) (kOf := D.kOf) (rd := D.rd)
          D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x hx)
        (fun y : D.ZG => (D.push y, D.rd y)) (fun _ => χ) dZ := by
  classical
  let sourceN : TwistSeries D.sourceTwist :=
    novikovSeries D.labelDegree (ndCone (DZc := D.DZc))
      (fun x hx => ndCone_finite_lists D.hDZrk D.hDZTop x hx)
      (fun y : D.ZG => (y, (0 : ℤ))) (fun _ => χ) dZ
  let targetN : TwistSeries D.targetTwist :=
    novikovSeries D.θW (targetCone (a := D.a) (kOf := D.kOf) (rd := D.rd)
        D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin)
      (fun x hx => targetCone_finite_lists (a := D.a) (kOf := D.kOf) (rd := D.rd)
        D.hrk D.hEffTop D.hk D.hfincoord D.hpushFin x hx)
      (fun y : D.ZG => (D.push y, D.rd y)) (fun _ => χ) dZ
  change D.substitutionKernel.hom sourceN = targetN
  refine TwistSeries.ext_of_mem fun q hqK hqg => ?_
  let p₀ : (D.ZG × ℤ) × (D.B →₀ ℕ) := ((dZ, (0 : ℤ)), (0 : D.B →₀ ℕ))
  have hp₀K : p₀ ∈ D.sourceTwist.K :=
    (D.sourceTwist_mem p₀).mpr ((mem_ndCone (DZc := D.DZc)).mpr ⟨hdZ, le_refl 0⟩)
  have hp₀g : D.sourceTwist.good p₀ := by
    rw [D.sourceTwist_good]
    dsimp only [p₀]
    intro b _; simp
  have hsource_coeff_ne : ∀ p : (D.ZG × ℤ) × (D.B →₀ ℕ), p ≠ p₀ →
      sourceN.coeff p = 0 := by
    intro p hpne
    by_cases hp : p ∈ D.sourceTwist.K ∧ D.sourceTwist.good p
    · dsimp only [sourceN]
      rw [novikovSeries_def, familySeries_coeff, if_pos hp]
      have hne' : p ≠ (((dZ, (0 : ℤ)), (0 : D.B →₀ ℕ))) := hpne
      rw [if_neg hne']
    · exact sourceN.coeff_eq_zero p hp
  have hsrc_coeff_p₀ : sourceN.coeff p₀ = χ := by
    dsimp only [sourceN]
    rw [novikovSeries_def, familySeries_coeff, if_pos ⟨hp₀K, hp₀g⟩]
    simp [p₀]
  have htarget_coeff : targetN.coeff q =
      if q = ((D.push dZ, D.rd dZ), (0 : D.BW →₀ ℕ)) then χ else 0 := by
    dsimp only [targetN]
    rw [novikovSeries_def, familySeries_coeff, if_pos ⟨hqK, hqg⟩]
    by_cases hq : q = ((D.push dZ, D.rd dZ), (0 : D.BW →₀ ℕ))
    · simp [hq]
    · simp [hq]
  rw [TwistKernel.hom_coeff D.substitutionKernel sourceN ⟨hqK, hqg⟩]
  rw [htarget_coeff]
  by_cases hq_eq : q = ((D.push dZ, D.rd dZ), (0 : D.BW →₀ ℕ))
  · rw [if_pos hq_eq]
    have hker_p₀ : D.kernelCoeff p₀ q = 1 := by
      rw [hq_eq]
      dsimp only [p₀]
      rw [kernelCoeff]
      have hcond0 : D.rd dZ = D.rd dZ + (0 : ℤ) -
          (0 : D.B →₀ ℕ).sum (fun b n => (n : ℤ) * D.kOf b) := by simp
      rw [if_pos hcond0, D.kappa_zero_e dZ hdZ]
      simp
    have hp₀_mem : p₀ ∈ D.substitutionKernel.src q := by
      change p₀ ∈ D.src q
      rw [D.mem_src_iff ⟨hqK, hqg⟩]
      exact ⟨hp₀K, hp₀g, by rw [hker_p₀]; norm_num⟩
    rw [Finset.sum_eq_single p₀]
    · change D.kernelCoeff p₀ q * sourceN.coeff p₀ = χ
      rw [hker_p₀, hsrc_coeff_p₀]
      simp
    · intro p hp_src hne
      rw [hsource_coeff_ne p hne, mul_zero]
    · intro hnot
      exact absurd hp₀_mem hnot
  · rw [if_neg hq_eq]
    apply Finset.sum_eq_zero
    intro p hp_src
    change p ∈ D.src q at hp_src
    have hp_info := (D.mem_src_iff ⟨hqK, hqg⟩).mp hp_src
    have hp_ne : p ≠ p₀ := by
      intro hpeq
      subst hpeq
      have hker := hp_info.2.2
      obtain ⟨hcond_p, hkap⟩ := D.kernelCoeff_ne_zero_imp hker
      have hk := D.kappa_zero_e dZ hdZ (q.1.1, q.2)
      rw [hk] at hkap
      have hpair : (q.1.1, q.2) = (D.push dZ, (0 : D.BW →₀ ℕ)) := by
        by_contra hne
        rw [if_neg hne] at hkap
        exact hkap rfl
      have hqeq : q = ((D.push dZ, D.rd dZ), (0 : D.BW →₀ ℕ)) := by
        have h1 : q.1.1 = D.push dZ := congrArg Prod.fst hpair
        have h2 : q.2 = 0 := congrArg Prod.snd hpair
        have h3 : q.1.2 = D.rd dZ := by
          simpa [p₀] using hcond_p
        rcases q with ⟨⟨ql, qv⟩, qm⟩
        simp only at h1 h2 h3
        exact Prod.ext (Prod.ext h1 h3) h2
      exact hq_eq hqeq
    rw [hsource_coeff_ne p hp_ne, mul_zero]

/-- The matrix entries of the substitution kernel are the kernel coefficients. -/
theorem substitutionKernel_ker (p : (D.ZG × ℤ) × (D.B →₀ ℕ))
    (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    D.substitutionKernel.ker p q = D.kernelCoeff p q := by
  rw [substitutionKernel]

/-- The source column of the substitution kernel. -/
theorem substitutionKernel_src (q : (D.Lam × ℤ) × (D.BW →₀ ℕ)) :
    D.substitutionKernel.src q = D.src q := by
  rw [substitutionKernel]

/-- The kernel coefficient at a pair satisfying the order condition. -/
theorem kernelCoeff_of_cond {p : (D.ZG × ℤ) × (D.B →₀ ℕ)}
    {q : (D.Lam × ℤ) × (D.BW →₀ ℕ)}
    (h : q.1.2 = D.rd p.1.1 + p.1.2 - p.2.sum (fun b n => (n : ℤ) * D.kOf b)) :
    D.kernelCoeff p q = D.kappa p.1.1 p.2 (q.1.1, q.2) := by
  rw [kernelCoeff, ite_eq_left h]

end CenterSubstitutionData

end HodgeAtoms

