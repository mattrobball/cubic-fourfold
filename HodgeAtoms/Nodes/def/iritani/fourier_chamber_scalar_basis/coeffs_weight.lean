module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.basis
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.recursion
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.weight
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

open scoped Classical in
/-- The recursively defined chamber coefficients are homogeneous: a family
satisfying the recursion equation at good pairs and vanishing at bad pairs,
with homogeneous input families `a` and `u` over the ordinary cohomology ring,
has only coefficients of the weight dictated by `w - d(i)`. -/
theorem fourierChamberScalarBasis_coeffs_weight
    {F : Type} [TopologicalSpace F] {K : ℕ} {L J : Type} [AddCommGroup L]
    [LinearOrder J] {C : AddSubmonoid L} {deg : L →+ ℤ} {theta : J → ℤ} {e : L →+ ℝ}
    (he : ∀ l, l ∈ C → l ≠ 0 → 0 < e l)
    (hfin : ∀ t : ℝ, {l | l ∈ C ∧ e l < t}.Finite)
    {beta : Module.Basis (Fin K) ℂ (OrdinaryCohomologyRing F ℂ)} {d : Fin K → ℕ}
    (hbeta : ∀ i n, n ≠ d i → (beta i) n = 0)
    {w : ℤ}
    {a : Fin K → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    {u : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)}
    (ha_eq : ∀ i l m kk n, ((a i l m).coeff kk) n ≠ 0 →
      deg l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (kk : ℤ) + (n : ℤ) =
        ((d i : ℕ) : ℤ))
    (hu_eq : ∀ l m kk n, ((u l m).coeff kk) n ≠ 0 →
      deg l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (kk : ℤ) + (n : ℤ) = w)
    {cF : L → (J →₀ ℕ) → Fin K → Polynomial ℂ}
    (hc_bad : ∀ l m, (l ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < m j) → ∀ i, cF l m i = 0)
    (hc_good : ∀ l m, l ∈ C → (∀ j, Odd (theta j) → m j ≤ 1) →
      (∑ i, (cF l m i).map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ)) *
          Polynomial.C (beta i)) =
        u l m -
          ∑ i, ∑ p ∈ (fourierChamberScalarBasisParts C e hfin l m).erase (l, (m, 0)),
            if ∀ j, Odd (theta j) → m j ≤ 1 then
              bulkKoszulSign theta
                  (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                (((cF p.1 p.2.1 i).map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ))) *
                  a i (l - p.1) p.2.2)
              else 0) :
    ∀ l m i k, (cF l m i).coeff k ≠ 0 →
      deg l + m.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) =
        w - ((d i : ℕ) : ℤ) := by
  classical
  have aux : ∀ n, ∀ x, fourierChamberScalarBasisMeasure C e x = n → ∀ i k,
      (cF x.1 x.2 i).coeff k ≠ 0 →
      deg x.1 + x.2.sum (fun j e => (e : ℤ) * theta j) + 2 * (k : ℤ) =
        w - ((d i : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n (fun n ih => ?_)
    intro x hxμ i k hkne
    by_cases hgood : x.1 ∈ C ∧ ∀ j, Odd (theta j) → x.2 j ≤ 1
    · obtain ⟨hC, hodd⟩ := hgood
      have hcoeff : (cF x.1 x.2 i).coeff k =
          beta.repr (((u x.1 x.2 -
            ∑ i', ∑ p ∈ (fourierChamberScalarBasisParts C e hfin x.1 x.2).erase
                (x.1, (x.2, 0)),
              if ∀ j, Odd (theta j) → x.2 j ≤ 1 then
                bulkKoszulSign theta
                    (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                  (((cF p.1 p.2.1 i').map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ))) *
                    a i' (x.1 - p.1) p.2.2)
                else 0).coeff k)) i := by
        have hceq := hc_good x.1 x.2 hC hodd
        have h1 : (((∑ i', (cF x.1 x.2 i').map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ)) *
            Polynomial.C (beta i')).coeff k)) =
            ∑ i', ((cF x.1 x.2 i').coeff k) • beta i' := by
          rw [Polynomial.finsetSum_coeff]
          apply Finset.sum_congr rfl
          intro i' _
          rw [Polynomial.coeff_mul_C, Polynomial.coeff_map,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        rw [hceq] at h1
        have hr := congrFun (Module.Basis.repr_sum_self beta
          (fun i' => (cF x.1 x.2 i').coeff k)) i
        rw [h1]
        exact hr.symm
      by_contra hcon
      have hdi : ((d i : ℕ) : ℤ) ≠
          w - deg x.1 - x.2.sum (fun j e => (e : ℤ) * theta j) - 2 * (k : ℤ) := by
        intro hdi
        apply hcon
        linarith
      have hhomog : ∀ nn : ℕ, (nn : ℤ) ≠
          w - deg x.1 - x.2.sum (fun j e => (e : ℤ) * theta j) - 2 * (k : ℤ) →
          ((u x.1 x.2 -
            ∑ i', ∑ p ∈ (fourierChamberScalarBasisParts C e hfin x.1 x.2).erase
                (x.1, (x.2, 0)),
              if ∀ j, Odd (theta j) → x.2 j ≤ 1 then
                bulkKoszulSign theta
                    (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                  (((cF p.1 p.2.1 i').map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ))) *
                    a i' (x.1 - p.1) p.2.2)
                else 0).coeff k) nn = 0 := by
        intro nn hnn
        have hu0 : ((u x.1 x.2).coeff k) nn = 0 := by
          by_contra hne0
          have hEq := hu_eq x.1 x.2 k nn hne0
          apply hnn
          linarith
        have hcomp_sum : ∀ (s : Finset (Fin K))
            (g : Fin K → Polynomial (OrdinaryCohomologyRing F ℂ)),
            ((∑ i' ∈ s, g i').coeff k) nn = ∑ i' ∈ s, ((g i').coeff k) nn := by
          intro s g
          rw [Polynomial.finsetSum_coeff]
          simp [DirectSum.apply_eq_component]
        have hsum0 : ((∑ i', ∑ p ∈ (fourierChamberScalarBasisParts C e hfin x.1 x.2).erase
              (x.1, (x.2, 0)),
              if ∀ j, Odd (theta j) → x.2 j ≤ 1 then
                bulkKoszulSign theta
                    (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                  (((cF p.1 p.2.1 i').map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ))) *
                    a i' (x.1 - p.1) p.2.2)
                else 0).coeff k) nn = 0 := by
          rw [hcomp_sum]
          apply Finset.sum_eq_zero
          intro i' _
          have hcomp_sum' : ∀ (s : Finset (L × ((J →₀ ℕ) × (J →₀ ℕ))))
              (g : L × ((J →₀ ℕ) × (J →₀ ℕ)) →
                Polynomial (OrdinaryCohomologyRing F ℂ)),
              ((∑ p ∈ s, g p).coeff k) nn = ∑ p ∈ s, ((g p).coeff k) nn := by
            intro s g
            rw [Polynomial.finsetSum_coeff]
            simp [DirectSum.apply_eq_component]
          rw [hcomp_sum']
          apply Finset.sum_eq_zero
          intro p hp
          rw [if_pos hodd]
          have hpmem := (fourierChamberScalarBasisParts_mem he hfin).mp
            (Finset.mem_of_mem_erase hp)
          have hpw : ∀ k1, (cF p.1 p.2.1 i').coeff k1 ≠ 0 →
              deg p.1 + p.2.1.sum (fun j e => (e : ℤ) * theta j) +
                2 * (k1 : ℤ) = w - ((d i' : ℕ) : ℤ) := by
            intro k1 hk1
            exact ih _ (hxμ ▸ fourierChamberScalarBasis_measure_lt_of_mem_erase he hfin hp)
              (p.1, p.2.1) rfl i' k1 hk1
          have hdeg : deg p.1 + deg (x.1 - p.1) = deg x.1 := by
            have h1 := map_add deg p.1 (x.1 - p.1)
            rw [show p.1 + (x.1 - p.1) = x.1 by abel] at h1
            exact h1.symm
          exact fourierChamberScalarBasis_term_component_eq_zero
            (by abel) hpmem.2.2 hdeg _ hpw _
            (fun k2 nn' hne => ha_eq i' (x.1 - p.1) p.2.2 k2 nn' hne) hnn
        rw [Polynomial.coeff_sub]
        have hsubcomp : ∀ y1 y2 : OrdinaryCohomologyRing F ℂ,
            (y1 - y2) nn = (y1 nn) - (y2 nn) := by
          intro y1 y2
          simp [DirectSum.apply_eq_component]
        rw [hsubcomp, hu0, hsum0, sub_zero]
      have hrepr0 : beta.repr (((u x.1 x.2 -
            ∑ i', ∑ p ∈ (fourierChamberScalarBasisParts C e hfin x.1 x.2).erase
                (x.1, (x.2, 0)),
              if ∀ j, Odd (theta j) → x.2 j ≤ 1 then
                bulkKoszulSign theta
                    (p.2.1.toMultiset.sort ++ p.2.2.toMultiset.sort).get •
                  (((cF p.1 p.2.1 i').map (algebraMap ℂ (OrdinaryCohomologyRing F ℂ))) *
                    a i' (x.1 - p.1) p.2.2)
                else 0).coeff k)) i = 0 :=
        fourierChamberScalarBasis_repr_eq_zero_of_homogeneous hbeta hhomog hdi
      rw [hcoeff, hrepr0] at hkne
      exact hkne rfl
    · exfalso
      have hbadx : x.1 ∉ C ∨ ∃ j, Odd (theta j) ∧ 1 < x.2 j := by
        by_contra hcon
        apply hgood
        push_neg at hcon
        exact ⟨hcon.1, fun j hj => by have hle := hcon.2 j hj; omega⟩
      have hc0 := hc_bad x.1 x.2 hbadx i
      rw [hc0] at hkne
      simp at hkne
  intro l m i k hk
  exact aux _ (l, m) rfl i k hk

end HodgeAtoms
