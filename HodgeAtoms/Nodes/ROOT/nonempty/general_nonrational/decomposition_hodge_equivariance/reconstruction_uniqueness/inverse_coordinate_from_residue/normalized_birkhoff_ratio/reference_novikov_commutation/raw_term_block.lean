module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
public import HodgeAtoms.Nodes.def.iritani.stationary_factorization.product_relations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- Summing the raw summands of the ordinary Fourier solution value over a homogeneous basis
at the block with zero cotangent power and empty factor list yields the identity term at
`z = 0` and the duality applied to the correlator at negative `z`. -/
theorem ordinaryFourierSolutionRawTerm_zero_bulk_sum
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (A : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hA : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (j : ℕ)
      (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ), A d j x = cor d j [x])
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (l : L) (z : ℤ)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    (∑ i : Fin N, ordinaryFourierSolutionRawTerm bulkDegree exponent (fun _ => 1) b deg B cor τ
        (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0) l 0 z
        (d, 0, i, ((0 : L), (0 : J →₀ ℕ)), []))
      = if exponent d = l then
          (if z = 0 then (if d = 0 then x else 0)
           else if z < 0 then
             (if d = 0 then 0 else B.symm (A d ((-z).toNat - 1) x))
           else 0)
        else 0 := by
  classical
  have hterm : ∀ i : Fin N,
      ordinaryFourierSolutionRawTerm bulkDegree exponent (fun _ => 1) b deg B cor τ
        (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0) l 0 z
        (d, 0, i, ((0 : L), (0 : J →₀ ℕ)), []) =
      if exponent d = l ∧ z ≤ 0 then
        (b.repr x i) • genusZeroFundamentalSolution B b
          (fun j => decide (deg j % 2 = 1)) cor (b i) (decide (deg i % 2 = 1)) d 0
          ((-z).toNat)
      else 0 := by
    intro i
    by_cases hcond : exponent d = l ∧ z ≤ 0
    · have hguard : ¬ (exponent d +
            (((((0 : L), (0 : J →₀ ℕ)) : L × (J →₀ ℕ)) ::
              ([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.snd).map Prod.fst).sum ≠ l ∨
          (((((0 : L), (0 : J →₀ ℕ)) : L × (J →₀ ℕ)) ::
              ([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.snd).map Prod.snd).sum ≠
            (0 : J →₀ ℕ) ∨
          ((0 : ℕ) : ℤ) < z ∨
          ¬ (([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
        rcases hcond with ⟨hexp, hz⟩
        simp [hexp, not_lt.mpr hz]
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [ite_eq_right hguard, ite_eq_left hcond]
      have hword : ((((0 : L), (0 : J →₀ ℕ)) : L × (J →₀ ℕ)) ::
          ([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.snd).flatMap
            (fun x : L × (J →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) = [] := by simp
      rw [hword, bulkKoszulSign_of_monotone bulkDegree (([] : List J).get)
        (List.pairwise_iff_get.mp
          (List.Pairwise.nil : List.Pairwise (· ≤ ·) ([] : List J)))]
      simp [Polynomial.coeff_C_zero]
    · have hguard : (exponent d +
          (((((0 : L), (0 : J →₀ ℕ)) : L × (J →₀ ℕ)) ::
            ([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.snd).map Prod.fst).sum ≠ l ∨
          (((((0 : L), (0 : J →₀ ℕ)) : L × (J →₀ ℕ)) ::
            ([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.snd).map Prod.snd).sum ≠
            (0 : J →₀ ℕ) ∨
          ((0 : ℕ) : ℤ) < z ∨
          ¬ (([] : List (Fin N × (L × (J →₀ ℕ)))).map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ j, Odd (bulkDegree j) ∧ 1 < (0 : J →₀ ℕ) j)) := by
        by_cases hexp : exponent d = l
        · have hzgt : (0 : ℤ) < z := by
            have hle : ¬ z ≤ 0 := fun hz => hcond ⟨hexp, hz⟩
            omega
          simp [hexp, hzgt]
        · simp [hexp]
      rw [ordinaryFourierSolutionRawTerm_def]
      dsimp only
      rw [ite_eq_left hguard, ite_eq_right hcond]
  have hsum : (∑ i : Fin N, ordinaryFourierSolutionRawTerm bulkDegree exponent (fun _ => 1)
      b deg B cor τ (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0) l 0 z
      (d, 0, i, ((0 : L), (0 : J →₀ ℕ)), [])) =
      ∑ i : Fin N, if exponent d = l ∧ z ≤ 0 then
        (b.repr x i) • genusZeroFundamentalSolution B b
          (fun j => decide (deg j % 2 = 1)) cor (b i) (decide (deg i % 2 = 1)) d 0
          ((-z).toNat)
      else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    exact hterm i
  rw [hsum]
  by_cases hexp : exponent d = l
  · rw [ite_eq_left hexp]
    by_cases hz : z = 0
    · rw [ite_eq_left hz]
      have hcond : exponent d = l ∧ z ≤ 0 := ⟨hexp, by omega⟩
      have hstep : ∀ i : Fin N,
          (if exponent d = l ∧ z ≤ 0 then
            (b.repr x i) • genusZeroFundamentalSolution B b
              (fun j => decide (deg j % 2 = 1)) cor (b i) (decide (deg i % 2 = 1)) d 0
              ((-z).toNat)
          else 0) = if d = 0 then (b.repr x i) • b i else 0 := by
        intro i
        rw [ite_eq_left hcond]
        simp only [hz, neg_zero, Int.toNat_zero]
        rw [genusZeroFundamentalSolution_zero]
        by_cases hd : d = 0 <;> simp [hd]
      rw [Finset.sum_congr rfl (fun i _ => hstep i)]
      by_cases hd : d = 0
      · rw [ite_eq_left hd]
        rw [Finset.sum_congr rfl (fun i _ => by rw [ite_eq_left hd])]
        exact b.sum_repr x
      · rw [ite_eq_right hd]
        exact Finset.sum_eq_zero (fun i _ => by rw [ite_eq_right hd])
    · rw [ite_eq_right hz]
      by_cases hzneg : z < 0
      · rw [ite_eq_left hzneg]
        have hcond : exponent d = l ∧ z ≤ 0 := ⟨hexp, le_of_lt hzneg⟩
        have hpos : (0 : ℤ) < -z := by omega
        have htoNat : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (le_of_lt hpos)
        have hsucc : (-z).toNat = ((-z).toNat - 1) + 1 := by omega
        have hstep : ∀ i : Fin N,
            (if exponent d = l ∧ z ≤ 0 then
              (b.repr x i) • genusZeroFundamentalSolution B b
                (fun j => decide (deg j % 2 = 1)) cor (b i) (decide (deg i % 2 = 1)) d 0
                ((-z).toNat)
            else 0) =
            if d = 0 then 0 else
              (b.repr x i) • B.symm (A d ((-z).toNat - 1) (b i)) := by
          intro i
          rw [ite_eq_left hcond]
          by_cases hd : d = 0
          · conv_lhs => rw [hsucc]
            rw [genusZeroFundamentalSolution_succ]
            simp [hd]
          · conv_lhs => rw [hsucc]
            rw [genusZeroFundamentalSolution_succ]
            have hcount : (0 : Fin N →₀ ℕ).toMultiset.toList.countP
                (fun j => decide (deg j % 2 = 1)) = 0 := by simp
            simp [hd, hcount, descendantBulkCoefficient_at_zero,
              ← hA d ((-z).toNat - 1) (b i)]
        rw [Finset.sum_congr rfl (fun i _ => hstep i)]
        by_cases hd : d = 0
        · rw [ite_eq_left hd]
          exact Finset.sum_eq_zero (fun i _ => by rw [ite_eq_left hd])
        · rw [ite_eq_right hd]
          have hsumB : (∑ i : Fin N, (b.repr x i) • B.symm (A d ((-z).toNat - 1) (b i))) =
              B.symm (A d ((-z).toNat - 1) x) := by
            calc (∑ i : Fin N, (b.repr x i) • B.symm (A d ((-z).toNat - 1) (b i)))
                = ∑ i : Fin N, B.symm (A d ((-z).toNat - 1)
                    ((b.repr x i) • b i)) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  simp [map_smul]
              _ = B.symm (A d ((-z).toNat - 1) (∑ i : Fin N, (b.repr x i) • b i)) := by
                  simp only [map_sum]
              _ = B.symm (A d ((-z).toNat - 1) x) := by rw [b.sum_repr x]
          rw [Finset.sum_congr rfl (fun i _ => by rw [ite_eq_right hd])]
          exact hsumB
      · rw [ite_eq_right hzneg]
        have hcond : ¬ (exponent d = l ∧ z ≤ 0) := by
          rintro ⟨_, hle⟩; omega
        rw [Finset.sum_congr rfl (fun i _ => by rw [ite_eq_right hcond])]
        simp
  · rw [ite_eq_right hexp]
    have hcond : ¬ (exponent d = l ∧ z ≤ 0) := fun h => hexp h.1
    rw [Finset.sum_congr rfl (fun i _ => by rw [ite_eq_right hcond])]
    simp

end HodgeAtoms
