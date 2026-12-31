module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.Antichain
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.Algebra.Order.BigOperators.Sum.NatSub

public section

namespace HodgeAtoms

/-- The weight-zero exponent monoid over a finite index type is finitely generated:
there is a finite set of exponents whose additive closure is exactly the set of
exponents of weighted sum zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.weight_zero_exponent_fg"]
theorem weightZeroExponentMonoid_fg {ι : Type*} [Fintype ι] (w : ι → ℤ) :
    ∃ F : Finset (ι → ℕ), ∀ e : ι → ℕ,
      (e ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) ↔
        ∑ i, (e i : ℤ) * w i = 0) := by
  classical
  -- Nonzero weight-zero exponents.
  set P : (ι → ℕ) → Prop :=
    fun e => e ≠ 0 ∧ ∑ i, (e i : ℤ) * w i = 0 with hP
  set MinSet : Set (ι → ℕ) := {e | Minimal P e} with hMinSet
  have hmin_fin : MinSet.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain P)
  -- Weight zero is preserved by addition.
  have hsol_add : ∀ a b : ι → ℕ,
      (∑ i, (a i : ℤ) * w i = 0) → (∑ i, (b i : ℤ) * w i = 0) →
      ∑ i, ((a + b) i : ℤ) * w i = 0 := by
    intro a b ha hb
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, ha, hb,
      add_zero]
  -- Weight zero of a difference of a solution by a smaller solution.
  have hsol_sub : ∀ a b : ι → ℕ, b ≤ a →
      (∑ i, (a i : ℤ) * w i = 0) → (∑ i, (b i : ℤ) * w i = 0) →
      ∑ i, ((a - b) i : ℤ) * w i = 0 := by
    intro a b hab ha hb
    have hterm : ∀ i : ι, ((a - b) i : ℤ) * w i =
        (a i : ℤ) * w i - (b i : ℤ) * w i := by
      intro i
      have hbi : b i ≤ a i := hab i
      rw [Pi.sub_apply, Nat.cast_sub hbi, sub_mul]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ha, hb,
      sub_zero]
  -- Every weight-zero exponent lies in the closure of the minimal ones,
  -- by strong induction on the total degree.
  have key : ∀ n : ℕ, ∀ e : ι → ℕ, (∑ i, e i) = n →
      (∑ i, (e i : ℤ) * w i = 0) → e ∈ AddSubmonoid.closure MinSet := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih e hdeg hsol
    by_cases he0 : e = 0
    · subst he0
      exact AddSubmonoid.zero_mem _
    have hPe : P e := ⟨he0, hsol⟩
    -- A minimal nonzero solution below `e`.
    obtain ⟨f, hfmem, hfmin⟩ := WellFounded.has_min (r := (· < · : (ι → ℕ) → (ι → ℕ) → Prop))
      wellFounded_lt {g | g ≤ e ∧ P g} ⟨e, le_rfl, hPe⟩
    obtain ⟨hfe, hPf⟩ := hfmem
    have hfminP : Minimal P f := by
      refine ⟨hPf, ?_⟩
      intro g hg hgle
      have hgmem : g ∈ {g | g ≤ e ∧ P g} := ⟨hgle.trans hfe, hg⟩
      have hnotlt : ¬ g < f := hfmin g hgmem
      rcases (lt_or_eq_of_le hgle) with hlt | heq
      · exact absurd hlt hnotlt
      · rw [heq]
    have hfclosure : f ∈ AddSubmonoid.closure MinSet :=
      AddSubmonoid.subset_closure hfminP
    by_cases hfeq : f = e
    · subst hfeq
      exact hfclosure
    -- Subtract `f`; the difference has smaller total degree and weight zero.
    have hdeg_lt : (∑ i, (e - f) i) < n := by
      rw [← hdeg]
      exact TauCeti.sum_tsub_lt_sum hfe hPf.1
    have hdiff := ih (∑ i, (e - f) i) hdeg_lt (e - f) rfl
      (hsol_sub e f hfe hsol hPf.2)
    have hsum : f + (e - f) = e := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      exact Nat.add_sub_cancel' (hfe i)
    rw [← hsum]
    exact add_mem hfclosure hdiff
  -- Elements of the closure have weight zero.
  have hsol_of_mem : ∀ e ∈ AddSubmonoid.closure MinSet,
      ∑ i, (e i : ℤ) * w i = 0 := by
    intro e he
    induction he using AddSubmonoid.closure_induction with
    | mem x hx => exact hx.1.2
    | zero => simp
    | add x y _ _ hx hy => exact hsol_add x y hx hy
  refine ⟨hmin_fin.toFinset, ?_⟩
  intro e
  rw [Set.Finite.coe_toFinset]
  constructor
  · exact hsol_of_mem e
  · intro hsol
    exact key (∑ i, e i) e rfl hsol

end HodgeAtoms
