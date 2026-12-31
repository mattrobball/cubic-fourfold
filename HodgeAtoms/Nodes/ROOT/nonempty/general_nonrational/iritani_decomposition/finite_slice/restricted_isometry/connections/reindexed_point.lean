module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

/-!
The primary part of a Fourier chart factor, moved along an injective change of exponents and
translated: support, degree and parity of the resulting point.
-/

public section

open scoped BigOperators DirectSum

set_option autoImplicit false

namespace HodgeAtoms

/-- The primary part of a chart factor moved along an injective map of exponents that keeps the
degree, plus a translation with the same support, degree and parity. -/
theorem finiteSlice_reindexed_point {F L Λ J : Type} [TopologicalSpace F] [AddCommGroup Λ]
    {cone : Set L} {weight : L → ℤ} {bulk : J → ℤ}
    (Q : FourierChartFactors F L J cone weight bulk)
    (ex : L → Λ × ℤ) (hinj : Function.Injective ex) (D : AddSubmonoid Λ)
    (hcone : ∀ l ∈ cone, (ex l).1 ∈ D) (deg : Λ →+ ℤ) (du : ℤ)
    (hdeg : ∀ l ∈ cone, deg (ex l).1 + (ex l).2 * du = weight l)
    (heven : ∀ l ∈ cone, Even (weight l))
    (odd : J → Prop) (hodd : ∀ a, odd a → Odd (bulk a))
    (shift : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing F ℂ)
    (hshift : ∀ l m, shift l m ≠ 0 →
      l.1 ∈ D ∧ (∀ a, odd a → m a ≤ 1) ∧ Even (deg l.1 + l.2 * du))
    (hshiftDeg : ∀ l m n, (shift l m) n ≠ 0 →
      (n : ℤ) + (deg l.1 + l.2 * du) + m.sum (fun a e => (e : ℤ) * bulk a) = 2) :
    ∃ pt : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing F ℂ,
      FourierCoefficientReindex ex Q.primary (fun l m => pt l m - shift l m) ∧
      (∀ l m, pt (ex l) m = Q.primary l m + shift (ex l) m) ∧
      (∀ l m, l ∉ Set.range ex → pt l m = shift l m) ∧
      (∀ l m, pt l m ≠ 0 → l.1 ∈ D ∧ (∀ a, odd a → m a ≤ 1) ∧ Even (deg l.1 + l.2 * du)) ∧
      ∀ l m n, (pt l m) n ≠ 0 →
        (n : ℤ) + (deg l.1 + l.2 * du) + m.sum (fun a e => (e : ℤ) * bulk a) = 2 := by
  have hfin : ∀ l m, {d : L | ex d = l ∧ Q.primary d m ≠ 0}.Finite := fun l m =>
    (Set.Subsingleton.finite (s := {d | ex d = l}) fun x hx y hy => hinj (hx.trans hy.symm)).subset
      fun _ h => h.1
  obtain ⟨out, hout⟩ := fourierCoefficientReindex_exists_of_fibre_finite hfin
  have hval : ∀ l m, out (ex l) m = Q.primary l m :=
    fourierCoefficientReindex_apply_of_injective hout hinj
  have hoff : ∀ l m, l ∉ Set.range ex → out l m = 0 := fun l m hl =>
    fourierCoefficientReindex_eq_zero hout l m fun d hd => absurd ⟨d, hd⟩ hl
  have hprim : ∀ l m, out l m ≠ 0 → ∃ d ∈ cone, ex d = l ∧ out l m = Q.primary d m ∧
      ∀ a, odd a → m a ≤ 1 := by
    intro l m hne
    by_cases hl : l ∈ Set.range ex
    · obtain ⟨d, rfl⟩ := hl
      rw [hval] at hne
      have hs : ¬(d ∉ cone ∨ ∃ a, Odd (bulk a) ∧ 1 < m a) := fun h => hne (Q.support d m h).1
      refine ⟨d, by_contra fun h => hs (Or.inl h), rfl, hval d m, fun a ha => ?_⟩
      by_contra h
      exact hs (Or.inr ⟨a, hodd a ha, lt_of_not_ge h⟩)
    · exact absurd (hoff l m hl) hne
  refine ⟨fun l m => out l m + shift l m, ?_, fun l m => ?_, fun l m hl => ?_, fun l m h => ?_,
    fun l m n h => ?_⟩
  · simp only [add_sub_cancel_right]
    exact hout
  · dsimp only
    rw [hval]
  · dsimp only
    rw [hoff l m hl, zero_add]
  · by_cases ho : out l m = 0
    · refine hshift l m fun hs => h ?_
      dsimp only
      rw [ho, hs, add_zero]
    · obtain ⟨d, hd, rfl, -, hm⟩ := hprim l m ho
      refine ⟨hcone d hd, hm, ?_⟩
      rw [hdeg d hd]
      exact heven d hd
  · by_cases ho : (out l m) n = 0
    · refine hshiftDeg l m n fun hs => h ?_
      dsimp only
      rw [DirectSum.add_apply, ho, hs, add_zero]
    · have ho' : out l m ≠ 0 := fun h0 => ho (by rw [h0, DirectSum.zero_apply])
      obtain ⟨d, hd, rfl, hp, -⟩ := hprim l m ho'
      rw [hp] at ho
      rw [hdeg d hd]
      exact Q.primary_degree d m n ho

end HodgeAtoms
