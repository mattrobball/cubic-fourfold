module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight.api
import Mathlib.Algebra.Polynomial.Coeff

public section

namespace HodgeAtoms

/-- A finite sum of scalar series times homogeneous constant inputs is a homogeneous input: its
weight is the weight of the scalar series plus the degree of the constant input. -/
theorem fourierPositiveInputWeight_linear_combination {D I J ι : Type} [Fintype ι] (curve : D → ℤ)
    (bulk : J → ℤ) (degree : I → ℕ) (w : ℤ) (deg : ι → ℕ) (r : ι → I →₀ Polynomial ℂ)
    (hr : ∀ i a k, (r i a).coeff k ≠ 0 → degree a + 2 * k = deg i)
    (c : ι → D → (J →₀ ℕ) → Polynomial ℂ)
    (hc : ∀ i, FourierChamberScalarWeight Set.univ curve bulk (w - deg i) (c i))
    (p : D → (J →₀ ℕ) → ((I × ℕ) →₀ Polynomial ℂ))
    (hp : ∀ d m a n, p d m (a, n) = ∑ i, Polynomial.C ((c i d m).coeff n) * r i a) :
    FourierPositiveInputWeight curve bulk degree w p := by
  rw [fourierPositiveInputWeight_iff]
  refine ⟨fun d m hodd => ?_, fun d m a z k hne => ?_⟩
  · refine Finsupp.ext fun q => ?_
    obtain ⟨a, n⟩ := q
    rw [hp, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc i)).1 d m (Or.inr hodd),
      Polynomial.coeff_zero, map_zero, zero_mul]
  · rw [hp, Polynomial.finsetSum_coeff] at hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Polynomial.coeff_C_mul] at hi
    have h1 := ((fourierChamberScalarWeight_iff _ _ _ _ _).mp (hc i)).2 d m z (left_ne_zero_of_mul hi)
    have h2 := hr i a k (right_ne_zero_of_mul hi)
    have h3 : (degree a : ℤ) + 2 * (k : ℤ) = (deg i : ℤ) := by exact_mod_cast h2
    omega

end HodgeAtoms
