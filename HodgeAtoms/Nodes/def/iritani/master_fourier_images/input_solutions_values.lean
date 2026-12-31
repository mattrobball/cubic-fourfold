module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.convolution
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.zero

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical in
/-- The convolution of a positive input `p` with positive inputs `vA a` has
the ordinary Fourier solution value given by the same convolution of the
solution values, also when the index type `B` is empty (both convolutions
are then zero). Provided the shifted exponents stay in a cone `C` containing
the Novikov exponents, the support of `τ` and the supports of the `vA a`,
with only finitely many shifts below each exponent. -/
theorem fourierInputSolutionValue_convolution_or_zero
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    {Dm B : Type} (hDm : Nonempty Dm)
    (p : Dm → (J →₀ ℕ) → ((B × ℕ) →₀ Polynomial ℂ)) (shift : Dm → L)
    (vA : B × ℕ → L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (outA : B × ℕ → L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hA : ∀ a, OrdinaryFourierSolutionValue Y bulkDegree exponent character τ (vA a) (outA a))
    {C : AddSubmonoid L} (hexp : ∀ d, exponent d ∈ C)
    (hτ : ∀ l m, τ l m ≠ 0 → l ∈ C)
    (hvA : ∀ a x n, vA a x n ≠ 0 → x ∈ C)
    (hdfin : ∀ l, {d0 : Dm | l - shift d0 ∈ C}.Finite) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then 0 else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift s.1) s.2.1.2)))
      (fun l m z => if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then 0 else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              outA (q.1.1, q.2) (l - shift s.1) s.2.1.2 (z - q.1.2))) := by
  by_cases hB : Nonempty B
  · have := hB
    have := hDm
    exact ordinaryFourierSolutionValue_convolution Y bulkDegree exponent character τ
      p shift vA outA hA hexp hτ hvA hdfin
  · have : IsEmpty B := ⟨fun b => hB ⟨b⟩⟩
    have hzV : (fun l m => if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then 0 else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              (Polynomial.X ^ q.1.2 * vA (q.1.1, q.2) (l - shift s.1) s.2.1.2)))
      = fun _ _ => 0 := by
      funext l m
      by_cases hodd : ∃ j, Odd (bulkDegree j) ∧ 1 < m j
      · rw [ite_eq_left hodd]
      · rw [ite_eq_right hodd]
        simp [finsum_of_isEmpty]
    have hzB : (fun l m z => if ∃ j, Odd (bulkDegree j) ∧ 1 < m j then 0 else
        ∑ᶠ s : Dm × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
          (bulkKoszulSign bulkDegree (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
              s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
            (∑ᶠ q : (B × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
              outA (q.1.1, q.2) (l - shift s.1) s.2.1.2 (z - q.1.2)))
      = fun _ _ _ => 0 := by
      funext l m z
      by_cases hodd : ∃ j, Odd (bulkDegree j) ∧ 1 < m j
      · rw [ite_eq_left hodd]
      · rw [ite_eq_right hodd]
        simp [finsum_of_isEmpty]
    rw [hzV, hzB]
    exact ordinaryFourierSolutionValue_zero Y bulkDegree exponent character τ

end HodgeAtoms
