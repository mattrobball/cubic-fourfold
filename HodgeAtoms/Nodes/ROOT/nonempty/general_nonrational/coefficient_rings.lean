module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.completed_algebra_and_subrings.polynomial_coefficient_subring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.completed_algebra_and_subrings.finite_homogeneous_subring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf

public section

open AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The coefficient rings of a smooth proper scheme over a field equipped with an ample
line bundle `L`, with coefficients in a commutative ring `K`. The numerical inputs
`m`, `s`, and `k` index and grade the variables. The ambient ring is the ample-energy
completion with formal-power-series coefficients over `K`. Its two subrings consist of
the series with polynomial coefficients and the finite sums of weighted homogeneous
series in that subring. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings"]
noncomputable def coefficientRings
    {F : Type} [Field F] (Y : Scheme)
    [Y.Over (Spec (.of F))] [IsProper (Y ↘ Spec (.of F))]
    (d : ℕ) [SmoothOfRelativeDimension d (Y ↘ Spec (.of F))]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (_hL : IsAmple Y L)
    (K : Type) [CommRing K]
    (m s : ℕ) (_hms : m ≤ s)
    (k : {i : Fin (s + 1) // m < i.val} → ℕ) (_hk : ∀ i, 2 ≤ k i) :
    let I := Option {i : Fin (s + 1) // m < i.val}
    let M := ↥(effectiveNumericalCurveClasses (Y ↘ Spec (.of F)))
    let energy := energyOnEffectiveNumericalClasses (Y ↘ Spec (.of F)) L
    let curveDegree : M →+ ℤ := 2 • numericalTangentFirstChernDegree (k := F) (X := Y) d
    let variableWeight : I → ℤ := fun
      | none => 2
      | some i => 2 - 2 * (k i : ℤ)
    CoefficientRingsData M I K energy curveDegree variableWeight := by
  classical
  intro I M energy curveDegree variableWeight
  have hpolynomial := Classical.choose_spec (polynomial_coefficient_subring M I K energy)
  have hfinite := Classical.choose_spec
    (finite_homogeneous_subring M I K energy curveDegree variableWeight)
  refine {
    polynomial := Classical.choose (polynomial_coefficient_subring M I K energy)
    finiteHomogeneous :=
      Classical.choose (finite_homogeneous_subring M I K energy curveDegree variableWeight)
    polynomial_mem_iff := hpolynomial
    finiteHomogeneous_mem_iff := hfinite.1
    finiteHomogeneous_le_polynomial := ?_ }
  intro a ha
  exact (hpolynomial a).mpr (hfinite.2 a ((hfinite.1 a).mp ha))

end HodgeAtoms
