module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

open scoped Classical in
/-- From coefficients `cF` satisfying the chamber recursion, the scalar
reindexing and the chamber scalar action produce values summing to `U`: the
scalar families are the reindexing of `cF` along `l ↦ (l, 0)`, the values are
the scalar actions on `a`, and `U` agrees with `u` at second coordinate zero
and vanishes at bad pairs and nonzero second coordinates. -/
theorem fourierChamberScalarBasis_values
    {K : ℕ} {L J : Type} [AddCommGroup L] [LinearOrder J]
    {H : Type} [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {theta : J → ℤ} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {beta : Module.Basis (Fin K) ℂ H}
    {a : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    {U : (L × ℤ) → (J →₀ ℕ) → Polynomial H}
    {u : L → (J →₀ ℕ) → Polynomial H}
    (hU0 : ∀ l m, U (l, 0) m = u l m)
    (hU_supp : ∀ x m, x.2 ≠ 0 ∨ x.1 ∉ C ∨ (∃ j, Odd (theta j) ∧ 1 < m j) →
      U x m = 0)
    (ha_supp : ∀ i x m, x.2 ≠ 0 ∨ x.1 ∉ C → a i x m = 0)
    (ha0 : ∀ i, a i (0, 0) 0 = Polynomial.C (beta i))
    {cF : L → (J →₀ ℕ) → Fin K → Polynomial ℂ}
    (hc_bad : ∀ l m, (l ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < m j) → ∀ i, cF l m i = 0)
    (hu_decomp : ∀ l m, l ∈ C → (∀ j, Odd (theta j) → m j ≤ 1) →
      u l m = ∑ i, (((cF l m i).map (algebraMap ℂ H) * Polynomial.C (beta i)) +
        ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              (((cF p.1 p.2.1 i).map (algebraMap ℂ H)) *
                a i (l - p.1, 0) p.2.2)
            else 0))) :
    ∃ scalar : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      ∃ value : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial H,
        (∀ i, FourierCoefficientReindex (fun l => (l, (0 : ℤ)))
          (fun l m => cF l m i) (scalar i) ∧
          FourierChamberScalarAction theta (scalar i) (a i) (value i)) ∧
        U = ∑ i, value i := by
  classical
  have hscalar_ex : ∀ i, ∃ scalar : (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ,
      FourierCoefficientReindex (fun l => (l, 0)) (fun l m => cF l m i) scalar ∧
      (∀ l m, scalar (l, 0) m = cF l m i) ∧
      ∀ l k m, k ≠ 0 → scalar (l, k) m = 0 :=
    fun i => fourierCoefficientReindex_exists_inclusion _
  choose scalar hscalar using hscalar_ex
  have hscalar_re := fun i => (hscalar i).1
  have hscalar0 := fun i => (hscalar i).2.1
  have hscalarK := fun i => (hscalar i).2.2
  have hscalar_supp : ∀ i x m, x.2 ≠ 0 ∨ x.1 ∉ C → scalar i x m = 0 := by
    intro i x m hx
    obtain ⟨l, k⟩ := x
    rcases hx with hk | hl
    · exact hscalarK i l k m hk
    · by_cases hk2 : k = 0
      · subst hk2
        rw [hscalar0 i l m]
        exact hc_bad l m (Or.inl hl) i
      · exact hscalarK i l k m hk2
  have hval_ex : ∀ i, ∃ v : (L × ℤ) → (J →₀ ℕ) → Polynomial H,
      FourierChamberScalarAction theta (scalar i) (a i) v ∧
      (∀ l k m, k ≠ 0 → v (l, k) m = 0) ∧
      ∀ l m, v (l, 0) m =
        ∑ p ∈ fourierChamberScalarBasisParts C e hfin l m,
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              (((scalar i (p.1, 0) p.2.1).map (algebraMap ℂ H)) *
                a i (l - p.1, 0) p.2.2)
            else 0) :=
    fun i => fourierChamberScalarBasis_action_exists he hfin (hscalar_supp i) (ha_supp i)
  choose value hvalue using hval_ex
  have hact := fun i => (hvalue i).1
  have hvK := fun i => (hvalue i).2.1
  have hvsum := fun i => (hvalue i).2.2
  refine ⟨scalar, value, fun i => ⟨hscalar_re i, hact i⟩, ?_⟩
  funext ⟨l, k⟩ m
  by_cases hk : k = 0
  · subst hk
    by_cases hgood : l ∈ C ∧ ∀ j, Odd (theta j) → m j ≤ 1
    · obtain ⟨hlC, hodd⟩ := hgood
      have hlead_mem : (l, (m, 0)) ∈ fourierChamberScalarBasisParts C e hfin l m :=
        (fourierChamberScalarBasisParts_mem he hfin).mpr ⟨hlC, by simp, by simp⟩
      have hsplit : ∀ i, value i (l, 0) m =
          ((cF l m i).map (algebraMap ℂ H) * Polynomial.C (beta i)) +
          ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
            (if ∀ j, Odd (theta j) → m j ≤ 1 then
              bulkKoszulSign theta
                  (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                (((cF p.1 p.2.1 i).map (algebraMap ℂ H)) *
                  a i (l - p.1, 0) p.2.2)
              else 0) := by
        intro i
        rw [hvsum i l m, ← Finset.add_sum_erase _ _ hlead_mem]
        congr 1
        · rw [if_pos hodd,
            fourierChamberScalarBasis_bulkKoszulSign_sorted, one_smul, sub_self,
            hscalar0 i l m, ha0 i]
        · apply Finset.sum_congr rfl
          intro p _
          rw [if_pos hodd, if_pos hodd, hscalar0 i p.1 p.2.1]
      rw [hU0 l m, hu_decomp l m hlC hodd]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (hsplit i).symm
    · have hbad2 : l ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < m j := by
        by_contra hcon
        apply hgood
        push_neg at hcon
        exact ⟨hcon.1, fun j hj => by have hle := hcon.2 j hj; omega⟩
      have hu0 : U (l, 0) m = 0 := hU_supp (l, 0) m (by
        rcases hbad2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
      rw [hu0]
      simp only [Finset.sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [hvsum i l m]
      apply Finset.sum_eq_zero
      intro p hp
      by_cases hodd2 : ∀ j, Odd (theta j) → m j ≤ 1
      · exfalso
        apply hgood
        refine ⟨?_, hodd2⟩
        have hpmem := (fourierChamberScalarBasisParts_mem he hfin).mp hp
        have hmemC : p.1 + (l - p.1) ∈ C := add_mem hpmem.1 hpmem.2.1
        rwa [show p.1 + (l - p.1) = l by abel] at hmemC
      · rw [if_neg hodd2]
  · rw [hU_supp (l, k) m (Or.inl hk)]
    simp only [Finset.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact hvK i l k m hk

end HodgeAtoms
