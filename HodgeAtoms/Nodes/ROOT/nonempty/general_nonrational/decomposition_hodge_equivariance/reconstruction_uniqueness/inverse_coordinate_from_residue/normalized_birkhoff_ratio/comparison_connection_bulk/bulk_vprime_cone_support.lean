module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical

namespace HodgeAtoms

/-- The explicit bulk covariant derivative `bulkVPrime` vanishes at `(l, m)` whenever `l.1 ∉ Wdeg`,
provided the curve exponents land in `Wdeg` and both `τ` and `v` vanish outside `Wdeg`. -/
@[blueprint "HodgeAtoms.bulkVPrime_eq_zero_of_not_mem_cone"]
theorem bulkVPrime_eq_zero_of_not_mem_cone
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ)
    (deg : K → ℤ)
    (ex' : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (ch' : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N' : ℕ} (b' : Module.Basis (Fin N') ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg' : Fin N' → ℕ)
    (B' : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor' : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn' : OrdinaryFundamentalSolutionInputs Y B' cor')
    (τ' : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v' : (Λ × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hexM : ∀ dd, (ex' dd).1 ∈ Wdeg)
    (hτs : ∀ l m, l.1 ∉ Wdeg → τ' l m = 0)
    (hvs : ∀ l m, l.1 ∉ Wdeg → v' l m = 0)
    (a : K) (l : Λ × ℤ) (m : K →₀ ℕ) (hl : l.1 ∉ Wdeg) :
    bulkVPrime Y deg ex' ch' b' deg' B' cor' τ' v' a l m = 0 := by
  by_cases hrep : ∃ j, Odd (deg j) ∧ 1 < m j
  · exact bulkVPrime_of_repeated Y deg ex' ch' b' deg' B' cor' τ' v' a l m hrep
  · rw [bulkVPrime_of_not_repeated Y deg ex' ch' b' deg' B' cor' τ' v' a l m hrep]
    have hd0 : bulkDerivV1 deg a v' l m = 0 := Polynomial.ext fun n => by
      rw [Polynomial.coeff_zero]
      cases n with
      | zero => exact bulkDerivV1_coeff_zero deg a v' l m
      | succ n => rw [bulkDerivV1_coeff_succ, hvs l _ hl, Polynomial.coeff_zero, smul_zero]
    have hs0 : bulkStarTauV Y deg ex' ch' b' deg' B' cor' τ' v' a l m = 0 := by
      rw [bulkStarTauV_def]
      refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
      by_cases hcond : (ex' s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
          (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length
      · rw [ite_eq_left hcond]
        have hnot_all : ¬ (s.2.1.1.1 ∈ Wdeg ∧ s.2.2.1.1.1 ∈ Wdeg ∧ ∀ y ∈ s.2.2.2.1, y.1.1 ∈ Wdeg) := by
          rintro ⟨h1, h2, h3⟩
          apply hl
          have hsum1 : (ex' s.1).1 + s.2.1.1.1 + s.2.2.1.1.1 + (s.2.2.2.1.map fun y => y.1.1).sum = l.1 := by
            have hfst := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hcond.1
            have hL : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)), ys.sum.1.1 = (ys.map fun y => y.1.1).sum := by
              intro ys; induction ys with | nil => rfl | cons y ys ih => simp [List.sum_cons, ih]
            simpa [hL] using hfst
          rw [← hsum1]
          have hLmem : ∀ ys : List ((Λ × ℤ) × (K →₀ ℕ)),
              (∀ y ∈ ys, y.1.1 ∈ Wdeg) → (ys.map fun y => y.1.1).sum ∈ Wdeg := by
            intro ys; induction ys with
            | nil => intro _; exact Wdeg.zero_mem
            | cons y ys ih =>
              intro hall; simp only [List.map_cons, List.sum_cons]
              exact Wdeg.add_mem (hall y (List.mem_cons_self ..)) (ih fun z hz => hall z (List.mem_cons_of_mem y hz))
          exact Wdeg.add_mem (Wdeg.add_mem (Wdeg.add_mem (hexM s.1) h1) h2) (hLmem s.2.2.2.1 h3)
        by_cases h1 : s.2.1.1.1 ∉ Wdeg
        · rw [hvs _ _ h1, Polynomial.coeff_zero, bulkProdOrd_right_sum Y B' cor' hIn']
          have hz : (∑ t, b'.repr 0 t • bulkProdOrd Y b' (fun t => decide (deg' t % 2 = 1)) B' cor'
              (b' s.2.2.2.2.2.1) (decide (deg' s.2.2.2.2.2.1 % 2 = 1)) (b' t) s.1 s.2.2.2.2.1) = 0 :=
            Finset.sum_eq_zero fun t _ => by rw [map_zero, Finsupp.zero_apply, zero_smul]
          rw [hz, Polynomial.monomial_zero_right, smul_zero]
        · by_cases h2 : s.2.2.1.1.1 ∉ Wdeg
          · rw [hτs _ _ h2, map_zero, Finsupp.zero_apply, mul_zero, mul_zero, zero_smul]
          · push Not at h1 h2
            have h3 : ∃ y ∈ s.2.2.2.1, y.1.1 ∉ Wdeg := by
              by_contra hall; push Not at hall; exact hnot_all ⟨h1, h2, hall⟩
            obtain ⟨y, hy, hyW⟩ := h3
            have hprod0 : ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                fun q => (b'.repr (τ' q.1.1 q.1.2)) q.2).prod = 0 := by
              obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hy
              refine List.prod_eq_zero (List.mem_map.mpr ?_)
              have hidx_lt' : idx < (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length := by omega
              refine ⟨(s.2.2.2.1[idx], (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))[idx]), ?_, ?_⟩
              · rw [List.mem_iff_getElem]
                exact ⟨idx, by rw [List.length_zip]; omega, by simp⟩
              · rw [hτs _ _ hyW, map_zero, Finsupp.zero_apply]
            rw [hprod0, mul_zero, zero_mul, zero_smul]
      · rw [ite_eq_right hcond]
    rw [hd0, hs0, add_zero]

end HodgeAtoms
