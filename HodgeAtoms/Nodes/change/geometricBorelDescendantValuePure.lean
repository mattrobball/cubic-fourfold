module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.integral_degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- If the insertions are pure of the given degrees, then every nonzero coefficient of
a polynomial with the geometric value satisfies the same degree equation; hence two
nonzero coefficients have the same position. -/
theorem geometricBorelDescendantValue_coeff_eq (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {n : ℕ} (d : effectiveNumericalCurveClasses Y.structureMap)
    {ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ} (e : Fin n → ℕ) (ψ : Fin n → ℕ)
    (p : Polynomial ℂ) (hval : IsGeometricBorelDescendantValue Y n d ins ψ p)
    (hins : ∀ i k, (ins i) k ≠ 0 → k = e i)
    {r r' : ℕ} (hr : p.coeff r ≠ 0) (hr' : p.coeff r' ≠ 0) : r = r' := by
  have h1 := integral_coeff_eq Y n d ins e ψ p hval hins r hr
  have h2 := integral_coeff_eq Y n d ins e ψ p hval hins r' hr'
  omega

/-- If the insertions are pure of the given degrees, then a coefficient of a polynomial
with the geometric value in a position other than the unique degree forced by the
insertions vanishes. -/
theorem geometricBorelDescendantValue_coeff_eq_zero_of_ne (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {n : ℕ} (d : effectiveNumericalCurveClasses Y.structureMap)
    {ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ} (e : Fin n → ℕ) (ψ : Fin n → ℕ)
    (p : Polynomial ℂ) (hval : IsGeometricBorelDescendantValue Y n d ins ψ p)
    (hins : ∀ i k, (ins i) k ≠ 0 → k = e i)
    (r : ℕ)
    (h : 2 * (r : ℤ) ≠ (∑ i, ((e i : ℤ) + 2 * (ψ i : ℤ))) -
      2 * (TopologicalSpace.dim Y.over.left : ℤ) - novikovCurveDegree Y d - 2 * (n : ℤ) + 6) :
    p.coeff r = 0 := by
  by_contra hr
  exact h (integral_coeff_eq Y n d ins e ψ p hval hins r hr)

end HodgeAtoms
