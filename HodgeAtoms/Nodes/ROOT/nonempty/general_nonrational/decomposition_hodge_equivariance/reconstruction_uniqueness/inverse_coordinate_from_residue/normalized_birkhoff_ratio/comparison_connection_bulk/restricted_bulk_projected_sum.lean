module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_bulk_vprime
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.finite_bulk_derivative_terms
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical

namespace HodgeAtoms

/-- Project a weighted sum of master derivatives using ordinary admissible support. -/
@[blueprint "HodgeAtoms.restricted_bulk_projected_sum"]
theorem restricted_bulk_projected_sum
    (Y : SmoothProjectiveComplexVariety)
    {L K J : Type} [AddCommGroup L] [Fintype K] [LinearOrder K] [LinearOrder J]
    (p : K → ZMod 2) (degK : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτpar : ∀ l m q, (τ l m) q ≠ 0 → (Odd q ↔ Odd (m.sum fun j e => (e : ℤ) * theta j)))
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (a : K) (l : L) (n : K →₀ ℕ)
    (hfin : ∀ (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
        (exponent s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite) :
    bulkVPrime Y degK exponent character b deg B cor
      (fun l' n' => finiteSliceRestrictionCoefficient p c (τ l') n')
      (fun l' n' => finiteSliceRestrictionCoefficient p c (v l') n') a l n =
    finiteSliceRestrictionCoefficient p c
      ((∑ α ∈ (c a).support, c a α • bulkVPrime Y theta exponent character b deg B cor τ v α) l) n := by
  rw [← finiteSliceRestrictionCoefficient_bulkVPrime Y p degK theta hp c hc exponent character
    b deg hb B cor hIn τ hτpar v a l n (fun α m =>
      finite_bulk_derivative_terms exponent τ v α l m (hfin _))]
  simp only [finiteSliceRestrictionCoefficient_def, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => ?_
  exact smul_comm _ _ _

end HodgeAtoms
