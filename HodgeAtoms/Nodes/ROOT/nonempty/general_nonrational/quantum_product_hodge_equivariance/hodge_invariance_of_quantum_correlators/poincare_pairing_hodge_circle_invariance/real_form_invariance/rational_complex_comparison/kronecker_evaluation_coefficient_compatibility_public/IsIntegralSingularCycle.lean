module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.Logic.Encodable.Pi
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Kronecker evaluation commutes with the coefficient map `ℚ → ℂ`

Singular cochains are Tau Ceti's (`TopCat.singularCochainComplex`, values in `ULift K`); the
value of a cochain on a singular simplex `σ` is its value on the unit chain of `σ`. The
coefficient map on cohomology in degree `k` is that of
`HodgeAtoms.rationalToComplexBettiCoefficients`, the change of coefficients
`HodgeAtoms.singularCoefficientChange` along `ℚ → ℂ`, which applies `ℚ → ℂ` to every value. An integral chain is a finitely supported
function `z` from singular simplices to `ℤ`; its coefficient extension to `ℚ` or `ℂ`
weights each simplex by the image of its coefficient, so the Kronecker evaluation of a
cocycle `φ` on it is `Σ_σ z σ * φ σ`.

The fundamental class `[Y]` has no landed Lean, so the integral cycle is a variable. The
statement holds for every integral cycle `z` of degree `2N` (in particular for every
integral cycle representing `[Y]`), for the complex points of every complex scheme `Y`
(in particular every smooth connected projective variety of dimension `N`), and for every
rational and complex cocycle representative of `γ` and `j_{2N} γ`.
-/

@[expose] public section

universe u

namespace HodgeAtoms

open Convexity CategoryTheory
open scoped BigOperators Simplicial

/-- Integral singular cycles of degree `k` on a topological space `T`: a finitely supported
function `z` from singular `k`-simplices to `ℤ` with vanishing alternating face boundary
`∂ z = Σ_σ z σ Σ_i (-1)^i [d_i σ]`. In degree `0` every chain is a cycle. The face maps are
those of the singular simplicial set `TopCat.toSSet`, read on maps from the convex standard
simplex through `TopCat.toSSetObjEquiv`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.kronecker_evaluation_coefficient_compatibility.integral_singular_cycle"]
def IsIntegralSingularCycle (T : Type u) [TopologicalSpace T] (k : ℕ)
    (z : C(StdSimplex ℝ (Fin (k + 1)), T) →₀ ℤ) : Prop :=
  match k, z with
  | 0, _ => True
  | m + 1, z =>
    (z.sum fun σ n => n • ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val •
      Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of T) (.op (SimplexCategory.mk m)))
        ((TopCat.toSSet.obj (TopCat.of T)).δ i ((TopCat.toSSetObjEquiv (TopCat.of T)
          (.op (SimplexCategory.mk (m + 1)))).symm σ))) (1 : ℤ)) = 0


end HodgeAtoms
