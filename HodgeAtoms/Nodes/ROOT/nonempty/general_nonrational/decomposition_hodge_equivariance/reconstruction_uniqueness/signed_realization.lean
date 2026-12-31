module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.positive_realization
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Place the bulk monomial on the right before interpreting the column as a loop entry. -/
theorem exists_signedLoopEntry
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (p : K → ZMod 2) (e : D →+ ℝ) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : ℤ) (hu : u < 0) (g : D → ℤ) (w : K → ℤ)
    (q : ℕ) (δ : ℤ) (a : D → (K →₀ ℕ) → ℤ → ℕ → ℂ)
    (ha : ∀ d m k z, a d m k z ≠ 0 → OddSquarefree p m ∧
      g d + k * u + m.sum (fun i n => (n : ℤ) * w i) + 2 * (z : ℤ) + q = δ) :
    ∃ x : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)), ∀ d m k (z : ℤ),
      (((x.coeff d).coeff m).coeff k).coeff z =
        if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p m * q) * a d m k z.toNat else 0 := by
  refine exists_positiveLoopSeries_of_weight p e hfin u hu
    (fun d m => g d + m.sum (fun i n => (n : ℤ) * w i) + q - δ)
    (fun d m k z => if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p m * q) * a d m k z.toNat
      else 0) ?_
  intro d m k z hn
  split_ifs at hn with hz
  · obtain ⟨ho, hw⟩ := ha d m k z.toNat (right_ne_zero_of_mul hn)
    rw [Int.toNat_of_nonneg hz, mul_comm k u] at hw
    exact ⟨ho, hz, by omega⟩
  · exact absurd rfl hn

end HodgeAtoms
