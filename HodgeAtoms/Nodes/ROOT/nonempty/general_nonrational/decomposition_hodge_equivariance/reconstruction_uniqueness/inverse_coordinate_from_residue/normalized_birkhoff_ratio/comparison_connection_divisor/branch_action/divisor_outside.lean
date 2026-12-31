module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- The divisor connection preserves support in a submonoid of the first grading,
without requiring any finiteness of the fibres of that grading. -/
@[blueprint "HodgeAtoms.divisorVPrime_outside"]
theorem divisorVPrime_outside {G K : Type} [AddCommGroup G] [LinearOrder K]
    (Wdeg : AddSubmonoid G) (deg : K → ℤ) (wt : G × ℤ →+ ℂ) :
    let L := G × ℤ
    ∀ {Y : SmoothProjectiveComplexVariety} {NY : ℕ}
      (ex' : effectiveNumericalCurveClasses Y.structureMap → L)
      (_ : ∀ dd, (ex' dd).1 ∈ Wdeg)
      (ch' : effectiveNumericalCurveClasses Y.structureMap → ℂ)
      (bY : Module.Basis (Fin NY) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (dY : Fin NY → ℕ)
      (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
        List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (hInY : OrdinaryFundamentalSolutionInputs Y BY corY)
      (DY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (τ' : L → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (_ : ∀ l m, l.1 ∉ Wdeg → τ' l m = 0)
      (v' : L → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (_ : ∀ l m, l.1 ∉ Wdeg → v' l m = 0)
      (l : L) (m : K →₀ ℕ), l.1 ∉ Wdeg →
      divisorVPrime Y deg ex' ch' bY dY BY corY wt DY τ' v' l m = 0 := by
  intro L Y NY ex' hexM ch' bY dY BY corY hInY DY τ' hτs v' hvs l m hl
  by_cases hrep : ∃ j, Odd (deg j) ∧ 1 < m j
  · exact divisorVPrime_of_repeated Y deg ex' ch' bY dY BY corY wt DY τ' v' l m hrep
  rw [divisorVPrime_of_not_repeated Y deg ex' ch' bY dY BY corY wt DY τ' v' l m hrep,
    hvs l m hl, smul_zero, mul_zero, zero_add, bulkStarFamily_def]
  refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
  split
  · rename_i hc
    by_cases hv : s.2.1.1.1 ∈ Wdeg
    · by_cases hφ : s.2.2.1.1.1 ∈ Wdeg
      · let A : AddSubmonoid (L × (K →₀ ℕ)) :=
          Wdeg.comap ((AddMonoidHom.fst G ℤ).comp (AddMonoidHom.fst L (K →₀ ℕ)))
        have hout : ∃ y ∈ s.2.2.2.1, y ∉ A := by
          by_contra! hall
          have hmem : (l, m) ∈ A := by
            rw [← hc.1]
            exact A.add_mem (A.add_mem (A.add_mem (hexM s.1) hv) hφ)
              (bulkListSum_mem_of_mem A _ hall)
          exact hl hmem
        obtain ⟨y, hy, hny⟩ := hout
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hy
        have hz : i < (s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).length := by
          rw [List.length_zip, hc.2, min_self]
          exact hi
        have hp : ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
            fun r => bY.repr (τ' r.1.1 r.1.2) r.2).prod = 0 := by
          apply List.prod_eq_zero
          refine List.mem_map.mpr ⟨_, List.getElem_mem hz, ?_⟩
          rw [List.getElem_zip, hget]
          simp [hτs y.1 y.2 hny]
        rw [hp, mul_zero, zero_mul, zero_smul]
      · have h0 : s.2.2.1 ≠ 0 := by
          intro e
          apply hφ
          rw [e]
          exact Wdeg.zero_mem
        rw [divisorLetterFamily_def, hτs _ _ hφ, smul_zero, ite_eq_right h0,
          add_zero, map_zero, Finsupp.zero_apply, mul_zero, zero_smul]
    · rw [hvs _ _ hv, Polynomial.coeff_zero,
        bulkProdOrd_eq_zero_of_right_zero Y bY dY BY corY hInY, map_zero, smul_zero]
  · rfl

end HodgeAtoms
