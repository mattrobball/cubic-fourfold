module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

open scoped Classical in
/-- The leading term of the chamber scalar action of a sum of scalars is the
sum of the leading terms. -/
theorem fourierChamberScalarAction_sum_apply_lead {L J H : Type} {α : Type*}
    [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H] {theta : J → ℤ}
    {s : Finset α} {scalar : α → (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a : (L × ℤ) → (J →₀ ℕ) → Polynomial H} (l : L) (m : J →₀ ℕ) :
    (if ∀ j, Odd (theta j) → m j ≤ 1 then
      Polynomial.map (algebraMap ℂ H) ((∑ n ∈ s, scalar n) (l, 0) m) * a (0, 0) 0 else 0) =
    ∑ n ∈ s, (if ∀ j, Odd (theta j) → m j ≤ 1 then
      Polynomial.map (algebraMap ℂ H) (scalar n (l, 0) m) * a (0, 0) 0 else 0) := by
  by_cases hodd : ∀ j, Odd (theta j) → m j ≤ 1
  · rw [if_pos hodd]
    simp only [if_pos hodd, Finset.sum_apply, Polynomial.map_sum, Finset.sum_mul]
  · rw [if_neg hodd]
    simp only [if_neg hodd, Finset.sum_const_zero]


open scoped Classical in
/-- One split term of the chamber scalar action of a sum of scalars is the
sum of the corresponding split terms of the summands. -/
theorem fourierChamberScalarAction_sum_apply_parts_term {L J H : Type} {α : Type*}
    [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H] {theta : J → ℤ}
    {s : Finset α} {scalar : α → (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a : (L × ℤ) → (J →₀ ℕ) → Polynomial H} (l : L) (m : J →₀ ℕ)
    (p : L × ((J →₀ ℕ) × (J →₀ ℕ))) :
    (if ∀ j, Odd (theta j) → m j ≤ 1 then
      bulkKoszulSign theta
          (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
        (Polynomial.map (algebraMap ℂ H) ((∑ n ∈ s, scalar n) (p.1, 0) p.2.1) *
          a (l - p.1, 0) p.2.2)
      else 0) =
    ∑ n ∈ s, (if ∀ j, Odd (theta j) → m j ≤ 1 then
      bulkKoszulSign theta
          (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
        (Polynomial.map (algebraMap ℂ H) (scalar n (p.1, 0) p.2.1) * a (l - p.1, 0) p.2.2)
      else 0) := by
  by_cases hodd : ∀ j, Odd (theta j) → m j ≤ 1
  · rw [if_pos hodd]
    simp only [if_pos hodd, Finset.sum_apply, Polynomial.map_sum,
      Finset.sum_mul, Finset.smul_sum]
  · rw [if_neg hodd]
    simp only [if_neg hodd, Finset.sum_const_zero]

open scoped Classical in
/-- The split-sum terms of the chamber scalar action of a sum of scalars are
the sum of the split-sum terms of the summands. -/
theorem fourierChamberScalarAction_sum_apply_parts {L J H : Type} {α : Type*}
    [AddCommGroup L] [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {e : L →+ ℝ} {theta : J → ℤ}
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {s : Finset α} {scalar : α → (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a : (L × ℤ) → (J →₀ ℕ) → Polynomial H} (l : L) (m : J →₀ ℕ) :
    (∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
      (if ∀ j, Odd (theta j) → m j ≤ 1 then
        bulkKoszulSign theta
            (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          (Polynomial.map (algebraMap ℂ H) ((∑ n ∈ s, scalar n) (p.1, 0) p.2.1) *
            a (l - p.1, 0) p.2.2)
        else 0)) =
    ∑ n ∈ s, ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
      (if ∀ j, Odd (theta j) → m j ≤ 1 then
        bulkKoszulSign theta
            (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
          (Polynomial.map (algebraMap ℂ H) (scalar n (p.1, 0) p.2.1) * a (l - p.1, 0) p.2.2)
        else 0) :=
  (Finset.sum_congr rfl fun p _ =>
    fourierChamberScalarAction_sum_apply_parts_term (theta := theta) (s := s)
      (scalar := scalar) (a := a) l m p).trans Finset.sum_comm

/-- The chamber scalar action is additive in the scalar over a finite sum:
the value of the action of a sum of scalars at a chamber target is the sum
of the values, by the split expansion of the action. -/
theorem fourierChamberScalarAction_sum_apply {L J H : Type} {α : Type*} [AddCommGroup L]
    [LinearOrder J] [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {e : L →+ ℝ} {theta : J → ℤ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {s : Finset α} {scalar : α → (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ}
    {a : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    {value : α → (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (hs : ∀ n ∈ s, ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → scalar n x m = 0)
    (ha : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → a x m = 0)
    (hact : ∀ n ∈ s, FourierChamberScalarAction theta (scalar n) a (value n))
    {valueD : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    (hactD : FourierChamberScalarAction theta (∑ n ∈ s, scalar n) a valueD) :
    ∀ l m, valueD (l, 0) m = ∑ n ∈ s, value n (l, 0) m := by
  intro l m
  classical
  have hsD : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C → (∑ n ∈ s, scalar n) x m = 0 := by
    intro x m hx
    simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun n hn => hs n hn x m hx)
  have hexpD := fourierChamberScalarBasis_action_expand he hfin hsD ha hactD l m
  have hexp := fun n hn =>
    fourierChamberScalarBasis_action_expand he hfin (hs n hn) ha (hact n hn) l m
  rw [hexpD]
  conv_rhs => rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (fourierChamberScalarAction_sum_apply_lead (theta := theta) (s := s) (scalar := scalar) (a := a) l m)
    (fourierChamberScalarAction_sum_apply_parts (theta := theta) (s := s) (scalar := scalar) (a := a) hfin l m)

end HodgeAtoms
