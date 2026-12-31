module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Basic

public noncomputable section

namespace HodgeAtoms

open scoped Classical in
/-- The signed convolution of a positive input with a fixed family of values, as it occurs in
`master_fourier_homogeneous_input_values`: the value at a lattice exponent and a bulk monomial is
zero when an odd bulk variable is repeated, and otherwise the Koszul-signed sum over curve classes
and bulk splits and over the input indices and polynomial coefficients of the input coefficient
times the corresponding power of `X` times the family value at the shifted exponent. -/
@[blueprint "fourier_convolution_value"]
def FourierConvolutionValue {L D I J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H]
    [Algebra ℂ H] (bulk : J → ℤ) (coord : D → L)
    (f : I × ℕ → L → (J →₀ ℕ) → Polynomial H)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ)) :
    L → (J →₀ ℕ) → Polynomial H :=
  fun l m => if ∃ j, Odd (bulk j) ∧ 1 < m j then 0 else
    ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
      (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
          s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
        (∑ᶠ q : (I × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
          ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) (l - coord s.1) s.2.1.2 :
            Polynomial H) : Polynomial H)

open scoped Classical in
/-- The defining formula of `FourierConvolutionValue`. -/
@[blueprint "fourier_convolution_value_def"]
theorem fourierConvolutionValue_def {L D I J H : Type} [AddCommGroup L] [LinearOrder J] [Ring H]
    [Algebra ℂ H] (bulk : J → ℤ) (coord : D → L)
    (f : I × ℕ → L → (J →₀ ℕ) → Polynomial H)
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ)) (l : L) (m : J →₀ ℕ) :
    FourierConvolutionValue bulk coord f p l m = if ∃ j, Odd (bulk j) ∧ 1 < m j then 0 else
      ∑ᶠ s : D × {s : (J →₀ ℕ) × (J →₀ ℕ) // s.1 + s.2 = m},
        (bulkKoszulSign bulk (s.2.1.1.toMultiset.sort (fun a b : J => a ≤ b) ++
            s.2.1.2.toMultiset.sort (fun a b : J => a ≤ b)).get) •
          (∑ᶠ q : (I × ℕ) × ℕ, ((p s.1 s.2.1.1 q.1).coeff q.2) •
            ((Polynomial.X : Polynomial H) ^ q.1.2 * f (q.1.1, q.2) (l - coord s.1) s.2.1.2 :
              Polynomial H) : Polynomial H) := by
  rfl

end HodgeAtoms
