module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.order
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

/-- Coefficients of a chamber family in a frame with invertible leading term vanish outside a set of
exponents closed under adding elements of the cone as soon as the family does. -/
@[blueprint "fourier_chamber_scalar_basis_levels"]
theorem fourierChamberScalarBasis_eq_zero_of_level
    {F : Type} [TopologicalSpace F] {K : ℕ} {L J : Type} [AddCommGroup L]
    [LinearOrder J] {C : AddSubmonoid L} {theta : J → ℤ} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (level : Set L) (hlevel : ∀ l ∈ level, ∀ a ∈ C, l + a ∈ level)
    (beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ))
    (a : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
    (ha : ∀ i l m, ¬ (l.1 ∈ C ∧ l.2 = 0) → a i l m = 0)
    (haodd : ∀ i l m, (∃ j, Odd (theta j) ∧ 1 < m j) → a i l m = 0)
    (ha0 : ∀ i, a i (0, 0) 0 = Polynomial.C (beta i))
    (c : Fin K → L → (J →₀ ℕ) → Polynomial ℂ)
    (hc : ∀ i l m, (l ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < m j) → c i l m = 0)
    (scalar : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial ℂ)
    (hscalar : ∀ i, FourierCoefficientReindex (fun l : L => (l, (0 : ℤ))) (c i) (scalar i))
    (value : Fin K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ))
    (hvalue : ∀ i, FourierChamberScalarAction (H := OrdinaryCohomologyRing F ℂ) theta (scalar i)
      (a i) (value i))
    (hsum : ∀ (l : L) (m : J →₀ ℕ), l ∉ level → ∑ i, value i (l, 0) m = 0) :
    ∀ i l m, l ∉ level → c i l m = 0 := by
  classical
  have hscalar0 : ∀ i l m, scalar i (l, 0) m = c i l m := by
    intro i l m
    exact fourierCoefficientReindex_apply_of_injective (hscalar i)
      (fun a b h => congrArg Prod.fst h) l m
  have hscalar_supp : ∀ i x m, x.2 ≠ 0 ∨ x.1 ∉ C → scalar i x m = 0 := by
    intro i x m hx
    obtain ⟨l, k⟩ := x
    rcases hx with hk | hl
    · apply fourierCoefficientReindex_eq_zero (hscalar i) (l, k) m
      intro d hd
      exfalso
      apply hk
      have hsnd := congrArg Prod.snd hd
      simpa using hsnd.symm
    · by_cases hk2 : k = 0
      · subst hk2
        rw [hscalar0 i l m]
        exact hc i l m (Or.inl hl)
      · apply fourierCoefficientReindex_eq_zero (hscalar i) (l, k) m
        intro d hd
        exfalso
        apply hk2
        have hsnd := congrArg Prod.snd hd
        simpa using hsnd.symm
  have ha_supp : ∀ i x m, x.2 ≠ 0 ∨ x.1 ∉ C → a i x m = 0 := by
    intro i x m hx
    apply ha i x m
    intro hcon
    rcases hx with hk | hl
    · exact hk hcon.2
    · exact hl hcon.1
  have hμlt : ∀ (l : L) (m : J →₀ ℕ) (p : L × ((J →₀ ℕ) × (J →₀ ℕ))),
      p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)) →
      fourierChamberScalarBasisMeasure C e (p.1, p.2.1) <
        fourierChamberScalarBasisMeasure C e (l, m) := by
    intro l m p hp
    have hpmem := (fourierChamberScalarBasisParts_mem he hfin).mp
      (Finset.mem_of_mem_erase hp)
    have hne : (p.1, p.2.1) ≠ (l, m) := by
      intro heq
      apply (Finset.mem_erase.mp hp).1
      have hp22 : p.2.2 = 0 := by
        have h1 : p.2.1 = m := congrArg Prod.snd heq
        rw [h1] at hpmem
        ext j
        have hj : m j + p.2.2 j = m j := by
          have h2 := congrArg (fun f : J →₀ ℕ => f j) hpmem.2.2
          simpa [Finsupp.add_apply] using h2
        simp only [Finsupp.zero_apply]
        omega
      have hf1 : p.1 = l := congrArg Prod.fst heq
      have hf2 : p.2.1 = m := congrArg Prod.snd heq
      exact Prod.ext hf1 (Prod.ext hf2 hp22)
    exact fourierChamberScalarBasisMeasure_lt he hfin hpmem.1 hpmem.2.1
      (by abel) hpmem.2.2 hne
  have aux : ∀ n, ∀ x : L × (J →₀ ℕ),
      fourierChamberScalarBasisMeasure C e x = n → x.1 ∉ level → ∀ i,
        c i x.1 x.2 = 0 := by
    intro n
    refine Nat.strong_induction_on n (fun n ih => ?_)
    intro x hxμ hl i
    obtain ⟨l, m⟩ := x
    dsimp only
    by_cases hgood : l ∈ C ∧ ∀ j, Odd (theta j) → m j ≤ 1
    · obtain ⟨hlC, hodd⟩ := hgood
      have hp_notmem : ∀ p ∈ fourierChamberScalarBasisParts C e hfin l m,
          p.1 ∉ level := by
        intro p hp hp1
        have hpmem := (fourierChamberScalarBasisParts_mem he hfin).mp hp
        apply hl
        have hmem := hlevel p.1 hp1 (l - p.1) hpmem.2.1
        rwa [show p.1 + (l - p.1) = l by abel] at hmem
      have herase0 : ∀ i',
          (∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
            (if ∀ j, Odd (theta j) → m j ≤ 1 then
              bulkKoszulSign theta
                  (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                (((c i' p.1 p.2.1).map (algebraMap ℂ _)) *
                  a i' (l - p.1, 0) p.2.2)
              else 0)) = 0 := by
        intro i'
        apply Finset.sum_eq_zero
        intro p hp
        rw [if_pos hodd]
        have hμ := hμlt l m p hp
        have hcih := ih _ (hxμ ▸ hμ) (p.1, p.2.1) rfl
          (hp_notmem p (Finset.mem_of_mem_erase hp)) i'
        dsimp only at hcih
        rw [hcih]
        simp
      have hexp : ∀ i', value i' (l, 0) m =
          ((c i' l m).map (algebraMap ℂ _) * Polynomial.C (beta i')) +
          ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
            (if ∀ j, Odd (theta j) → m j ≤ 1 then
              bulkKoszulSign theta
                  (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                (((c i' p.1 p.2.1).map (algebraMap ℂ _)) *
                  a i' (l - p.1, 0) p.2.2)
              else 0) := by
        intro i'
        have hexp' := fourierChamberScalarBasis_action_expand he hfin
          (hscalar_supp i') (ha_supp i') (hvalue i') l m
        rw [hexp']
        congr 1
        · rw [if_pos hodd, hscalar0 i' l m, ha0 i']
        · apply Finset.sum_congr rfl
          intro p _
          rw [if_pos hodd, if_pos hodd, hscalar0 i' p.1 p.2.1]
      have hsum0 : (∑ i', (c i' l m).map (algebraMap ℂ _) *
          Polynomial.C (beta i')) = 0 := by
        have h1 : (∑ i', value i' (l, 0) m) = 0 := hsum l m hl
        have h2 : (∑ i', value i' (l, 0) m) =
            ∑ i', (c i' l m).map (algebraMap ℂ _) * Polynomial.C (beta i') := by
          apply Finset.sum_congr rfl
          intro i' _
          rw [hexp i', herase0 i', add_zero]
        exact h2.symm.trans h1
      have hcoeff0 : ∀ k, (c i l m).coeff k = 0 := by
        intro k
        have hk2 := congrArg (fun P : Polynomial (OrdinaryCohomologyRing F ℂ) =>
          P.coeff k) hsum0
        rw [Polynomial.finsetSum_coeff] at hk2
        have hsmul : ∀ i',
            (((c i' l m).map (algebraMap ℂ _) * Polynomial.C (beta i')).coeff k) =
              ((c i' l m).coeff k) • beta i' := by
          intro i'
          rw [Polynomial.coeff_mul_C, Polynomial.coeff_map,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        simp_rw [hsmul] at hk2
        simp only [Polynomial.coeff_zero] at hk2
        have hlin := (Fintype.linearIndependent_iff.mp beta.linearIndependent)
          (fun i' => (c i' l m).coeff k) hk2
        exact hlin i
      apply Polynomial.ext
      intro k
      simp [hcoeff0 k]
    · have hbad2 : l ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < m j := by
        by_contra hcon
        apply hgood
        push_neg at hcon
        exact ⟨hcon.1, fun j hj => by have hle := hcon.2 j hj; omega⟩
      exact hc i l m hbad2
  intro i l m hl
  exact aux _ (l, m) rfl hl i

end HodgeAtoms
