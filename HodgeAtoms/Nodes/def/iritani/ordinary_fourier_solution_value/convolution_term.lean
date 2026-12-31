module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.monomial
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical in
/-- One term of a convolution for ordinary Fourier solution values: a scalar
times `X ^ k` times the monomial shift by `m₀` (with its sign) of a positive
input, shifted in the exponent by `δ`, has the correspondingly transformed
solution value. -/
theorem ordinaryFourierSolutionValue_convolution_term
    (Y : SmoothProjectiveComplexVariety) {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (m₀ : J →₀ ℕ) (k : ℕ) (c : ℂ) (δ : L)
    {v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => c • (Polynomial.X ^ k *
        ((if m₀ ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get else 0) •
          v (l - δ) (m - m₀))))
      (fun l m z => c •
        ((if m₀ ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get else 0) •
          out (l - δ) (m - m₀) (z - k))) := by
  classical
  have h1 := ordinaryFourierSolutionValue_monomial_mul Y bulkDegree exponent character τ m₀ h
  have hX : ∀ k : ℕ, OrdinaryFourierSolutionValue Y bulkDegree exponent character τ
      (fun l m => Polynomial.X ^ k *
        ((if m₀ ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get else 0) • v l (m - m₀)))
      (fun l m z => (if m₀ ≤ m ∧ ∀ j, Odd (bulkDegree j) → m j ≤ 1 then
          bulkKoszulSign bulkDegree
            (m₀.toMultiset.sort ++ (m - m₀).toMultiset.sort).get else 0) •
        out l (m - m₀) (z - k)) := by
    intro k
    induction k with
    | zero =>
      simpa using h1
    | succ k ih =>
      have hstep := ordinaryFourierSolutionValue_X_mul Y bulkDegree exponent character τ ih
      convert hstep using 2
      · funext m; rw [pow_succ', mul_assoc]
      · funext m z; congr 2; push_cast; ring
  have h3 := ordinaryFourierSolutionValue_smul Y bulkDegree exponent character τ c (hX k)
  have h4 := ordinaryFourierSolutionValue_shift Y bulkDegree exponent character τ δ h3
  convert h4 using 2 <;> funext m <;> simp only [Pi.smul_apply]

end HodgeAtoms
