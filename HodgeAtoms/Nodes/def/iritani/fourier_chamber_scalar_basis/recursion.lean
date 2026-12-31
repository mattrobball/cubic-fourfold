module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Abel

public section

namespace HodgeAtoms

open scoped Classical in
/-- A split of `(l, m)` other than the leading split lies at strictly smaller
measure than `(l, m)`. -/
theorem fourierChamberScalarBasis_measure_lt_of_mem_erase {L J : Type} [AddCommGroup L]
    [LinearOrder J] {C : AddSubmonoid L} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {l : L} {m : J →₀ ℕ} {p : L × ((J →₀ ℕ) × (J →₀ ℕ))}
    (hp : p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0))) :
    fourierChamberScalarBasisMeasure C e (p.1, p.2.1) <
      fourierChamberScalarBasisMeasure C e (l, m) := by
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
    exact Prod.ext (congrArg (fun t : L × (J →₀ ℕ) => t.1) heq)
      (Prod.ext (congrArg (fun t : L × (J →₀ ℕ) => t.2) heq) hp22)
  exact fourierChamberScalarBasisMeasure_lt he hfin hpmem.1 hpmem.2.1
    (by abel) hpmem.2.2 hne

open scoped Classical in
/-- The recursively defined chamber coefficients for arbitrary coefficient
families `a` and `u` over a `ℂ`-algebra `H`: they vanish at bad pairs, satisfy
the coefficient equation at good pairs with the plain odd-variable condition,
and decompose `u` as the sum of the leading terms and the remaining splits. -/
theorem fourierChamberScalarBasis_exists_coeffs
    {K : ℕ} {L J : Type} [AddCommGroup L] [LinearOrder J]
    {H : Type} [Ring H] [Algebra ℂ H]
    {C : AddSubmonoid L} {theta : J → ℤ} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    (beta : Module.Basis (Fin K) ℂ H)
    (a : Fin K → L → (J →₀ ℕ) → Polynomial H)
    (u : L → (J →₀ ℕ) → Polynomial H) :
    ∃ cF : L → (J →₀ ℕ) → Fin K → Polynomial ℂ,
      (∀ l m, (l ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < m j) → ∀ i, cF l m i = 0) ∧
      (∀ l m, l ∈ C → (∀ j, Odd (theta j) → m j ≤ 1) →
        (∑ i, (cF l m i).map (algebraMap ℂ H) * Polynomial.C (beta i)) =
          u l m -
            ∑ i, ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
              if ∀ j, Odd (theta j) → m j ≤ 1 then
                bulkKoszulSign theta
                    (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                  (((cF p.1 p.2.1 i).map (algebraMap ℂ H)) *
                    a i (l - p.1) p.2.2)
                else 0) ∧
      (∀ l m, l ∈ C → (∀ j, Odd (theta j) → m j ≤ 1) →
        u l m = ∑ i, (((cF l m i).map (algebraMap ℂ H) * Polynomial.C (beta i)) +
          ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
            (if ∀ j, Odd (theta j) → m j ≤ 1 then
              bulkKoszulSign theta
                  (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                (((cF p.1 p.2.1 i).map (algebraMap ℂ H)) *
                  a i (l - p.1) p.2.2)
              else 0))) := by
  classical
  set bad : L × (J →₀ ℕ) → Prop :=
    fun x => ¬ (x.1 ∈ C ∧ ∀ j, Odd (theta j) → x.2 j ≤ 1) with hbad_def
  set Rhs : ∀ x, (∀ y, fourierChamberScalarBasisMeasure C e y <
        fourierChamberScalarBasisMeasure C e x → Fin K → Polynomial ℂ) →
      Polynomial H :=
    fun x rec => u x.1 x.2 -
      ∑ i, ∑ p ∈ (fourierChamberScalarBasisParts C e hfin x.1 x.2).erase
          (x.1, (x.2, 0)),
        if hμ : fourierChamberScalarBasisMeasure C e (p.1, p.2.1) <
            fourierChamberScalarBasisMeasure C e x then
          bulkKoszulSign theta
              (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            (((rec (p.1, p.2.1) hμ i).map (algebraMap ℂ H)) *
              a i (x.1 - p.1) p.2.2)
        else 0 with hRhs_def
  obtain ⟨cFp, hcF_bad, hcF_good⟩ :=
    fourierChamberScalarBasis_exists_rec beta bad Rhs
  have hc_bad : ∀ x, (x.1 ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < x.2 j) → ∀ i, cFp x i = 0 := by
    intro x hx i
    have h0 : cFp x = 0 := hcF_bad x (by
      intro hgood
      rcases hx with hl | ⟨j, hjo, hjm⟩
      · exact hl hgood.1
      · have hle := hgood.2 j hjo
        omega)
    rw [h0]
    rfl
  have hc_good : ∀ x, x.1 ∈ C → (∀ j, Odd (theta j) → x.2 j ≤ 1) →
      (∑ i, (cFp x i).map (algebraMap ℂ H) * Polynomial.C (beta i)) =
        Rhs x (fun y _ => cFp y) ∧
      ∀ i k, (cFp x i).coeff k =
        beta.repr ((Rhs x (fun y _ => cFp y)).coeff k) i := by
    intro x h1 h2
    apply hcF_good x
    intro hbadx
    exact hbadx ⟨h1, h2⟩
  have hRhs_eq : ∀ x, Rhs x (fun y _ => cFp y) = u x.1 x.2 -
      ∑ i, ∑ p ∈ (fourierChamberScalarBasisParts C e hfin x.1 x.2).erase
          (x.1, (x.2, 0)),
        if hμ : fourierChamberScalarBasisMeasure C e (p.1, p.2.1) <
            fourierChamberScalarBasisMeasure C e x then
          bulkKoszulSign theta
              (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
            (((cFp (p.1, p.2.1) i).map (algebraMap ℂ H)) *
              a i (x.1 - p.1) p.2.2)
        else 0 := by
    intro x
    rw [hRhs_def]
  have hc_good_plain : ∀ l m, l ∈ C → (∀ j, Odd (theta j) → m j ≤ 1) →
      (∑ i, (cFp (l, m) i).map (algebraMap ℂ H) * Polynomial.C (beta i)) =
        u l m -
          ∑ i, ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
            if ∀ j, Odd (theta j) → m j ≤ 1 then
              bulkKoszulSign theta
                  (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                (((cFp (p.1, p.2.1) i).map (algebraMap ℂ H)) *
                  a i (l - p.1) p.2.2)
              else 0 := by
    intro l m hlC hodd
    have herase_eq : ∀ i,
        (∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              (((cFp (p.1, p.2.1) i).map (algebraMap ℂ H)) *
                a i (l - p.1) p.2.2)
            else 0)) =
        ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
          (if hμ : fourierChamberScalarBasisMeasure C e (p.1, p.2.1) <
              fourierChamberScalarBasisMeasure C e (l, m) then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              (((cFp (p.1, p.2.1) i).map (algebraMap ℂ H)) *
                a i (l - p.1) p.2.2)
            else 0) := by
      intro i
      apply Finset.sum_congr rfl
      intro p hp
      rw [if_pos hodd, dif_pos (fourierChamberScalarBasis_measure_lt_of_mem_erase he hfin hp)]
    have hceq := (hc_good (l, m) hlC hodd).1
    rw [hRhs_eq (l, m)] at hceq
    dsimp only at hceq
    rw [hceq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (herase_eq i).symm
  have hu_decomp : ∀ l m, l ∈ C → (∀ j, Odd (theta j) → m j ≤ 1) →
      u l m = ∑ i, (((cFp (l, m) i).map (algebraMap ℂ H) * Polynomial.C (beta i)) +
        ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
          (if ∀ j, Odd (theta j) → m j ≤ 1 then
            bulkKoszulSign theta
                (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
              (((cFp (p.1, p.2.1) i).map (algebraMap ℂ H)) *
                a i (l - p.1) p.2.2)
            else 0)) := by
    intro l m hlC hodd
    rw [Finset.sum_add_distrib, hc_good_plain l m hlC hodd, sub_add_cancel]
  refine ⟨fun l m i => cFp (l, m) i, ?_, ?_, ?_⟩
  · intro l m h i
    exact hc_bad (l, m) h i
  · intro l m hlC hodd
    exact hc_good_plain l m hlC hodd
  · intro l m hlC hodd
    exact hu_decomp l m hlC hodd

end HodgeAtoms
