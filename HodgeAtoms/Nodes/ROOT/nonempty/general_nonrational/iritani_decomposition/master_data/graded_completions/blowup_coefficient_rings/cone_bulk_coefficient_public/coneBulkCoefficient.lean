module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneTensorCoefficient_eq_zero_of_mem

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms


end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])



/-- The coefficient of a cone-bulk graded completion `S[[M, b]]` at the curve class `c ∈ M` and
the bulk monomial `mb`: an `R`-linear map to the coefficient algebra `S`. In each degree `w` it
applies the coefficient map `coneTensorCoefficient c mb` of the polynomial algebra
`P = (S ⊗ R[M]) ⊗ R[b]` to the class of the degree-`w` component at the level
`N = coneBulkCoefficientLevel wt c mb`, where that coefficient map vanishes on the ideal `J_N`
(`coneTensorCoefficient_eq_zero_of_mem`), and sums over `w`. For `c = 0` and `mb = (0, ∅)` this is
the restriction `coneBulkZeroRestriction` to `Q = b = 0`, read at level `1` instead of `0`. -/
@[blueprint "cone_bulk_coefficient"]
noncomputable def coneBulkCoefficient
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (c : M) (mb : BulkIndex[d]) :
    degreewiseBulkCoordinateCompletion data.quotData →ₗ[R] S :=
  degreewiseCompletionLevelLift data.quotData (coneBulkCoefficientLevel wt c mb)
    (coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
    (coneTensorCoefficient_eq_zero_of_mem data c mb)

end HodgeAtoms.BlowupCoefficientRings
