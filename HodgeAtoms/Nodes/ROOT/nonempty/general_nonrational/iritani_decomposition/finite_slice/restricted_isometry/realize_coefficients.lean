module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.coefficient_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
public section

open scoped DirectSum BigOperators TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

/-- Realize a homogeneous coefficient array in the completed cone-bulk algebra. -/
theorem finiteSlice_realize_homogeneous_coefficients {du : ℤ} (hdu : du < 0)
    (laur : LaurentGradedCompletionData ℂ 2 du) {J M : Type}
    [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ} (hfin : ∀ B : ℝ, {β | wt β < B}.Finite)
    (enum : {n : ℕ // 0 < n} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (enum n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hex : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (enum n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d,
      ∀ (w : ℤ) (p : ℕ → ℤ → M → Idx[d] → ℂ), (∀ z k β ν, p z k β ν ≠ 0 →
        degM β + (E ν).sum (fun j m => (m : ℤ) * θ j) + 2 * (z : ℤ) + k * du = w) →
      ∃ x : coneBulkCompletedAlgebra data, ∀ z k β ν,
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν x) = p z k β ν := by
  classical
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  intro data w p hp
  have hE : ∀ ν : Idx[d], (E ν).sum (fun j e => (e : ℤ) * θ j) =
      (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 := by
    intro ν
    have h1 := enumerationExponent_sum d enum θ ν
    have h2 : (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 =
      ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) := rfl
    rw [h2, hex]
    simp only [nsmul_eq_mul, hθ] at h1
    exact h1
  have hS : ∀ β (ν : Idx[d]), ∃ s ∈ laur.grading
      (w - degM β - (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1),
      ∀ z k, laur.presentation.coefficient z k s = p z k β ν := by
    intro β ν
    apply exists_laurentCoefficient du hdu laur
    intro z k h
    have h1 := hp z k β ν h
    rw [hE] at h1
    omega
  choose s hs1 hs2 using hS
  obtain ⟨x, hx⟩ := exists_coneBulkCoefficient data hfin w s hs1
  refine ⟨x, fun z k β ν => ?_⟩
  rw [hx β ν, hs2]

end HodgeAtoms
