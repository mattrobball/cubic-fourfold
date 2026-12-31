module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.ZPow
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# The Kirwan map `κ_X`

Iritani's degeneration space `W` carries an action of `T = ℂˣ`, and `X = X × {∞}` is one of its
fixed components. The Kirwan map `κ_X : H_T^*(W; ℂ) → H^*(X; ℂ)` restricts an equivariant class to
`X` and then sets the equivariant parameter `λ = c₁(weight-one representation)` to `0`.

`T`-equivariant Borel cohomology `H_T^k(Y; ℂ)` of a space `Y` with continuous `ℂˣ`-action is
`H^k(ET ×_T Y; ℂ)`. In degree `k` we compute it on the `k`-th finite model
`E_k ×_T Y = ((ℂ^(k+1) ∖ {0}) × Y) / ℂˣ` of the Borel construction: `ℂ^(k+1) ∖ {0}` is
`2k`-connected with free scalar action, so the inclusion into `ET = ℂ^∞ ∖ {0}` is an isomorphism on
cohomology in degrees `≤ 2k`, in particular in degree `k`.

For a fixed component `X`, the action on `X` is trivial and `H_T^*(X; ℂ) = H^*(X; ℂ)[λ]`, so
setting `λ = 0` is restriction to the fibre `{[e₀]} × X` of `E_k ×_T X → E_k / T` over the base
point `[e₀] ∈ ℙ^k`.

The degeneration geometry supplies the deformation blowup `W`, its `T`-action, and the
infinity-component inclusion `X → W`; the definition uses their complex points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option maxHeartbeats 1200000

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The `k`-th finite model `E_k ×_T Y = ((ℂ^(k+1) ∖ {0}) × Y) / ℂˣ` of the Borel construction of a
space `Y` with continuous `ℂˣ`-action. The group `ℂˣ` acts diagonally, by scalar multiplication on
`ℂ^(k+1) ∖ {0}`; the quotient carries the quotient topology. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x.borel_approximation"]
def borelApproximation (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y]
    (k : ℕ) : TopCat.{u} :=
  TopCat.of (TauCeti.BalancedProduct ℂˣ ((Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))) Y)








end HodgeAtoms
