module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.ZPow
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import Mathlib.Topology.Category.TopCat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Groupoid.Discrete
import TauCeti.CategoryTheory.EquivalenceRelation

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







set_option linter.style.haveILetI false in
/-- The rank-one split torus acts continuously on the complex points of a scheme it acts on. -/
theorem complexPoint_continuousSMul (Y : Over S) [ModObj (Grp.X T) Y] :
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ContinuousSMul ℂˣ (ComplexPoint Y) := by
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let pair (p : ComplexPoint (Grp.X T) × ComplexPoint Y) :
      ComplexPoint (Grp.X T ⊗ Y) := lift p.1 p.2
  have hpair : Continuous pair := (analyticProductCompatibility (Grp.X T) Y).symm.continuous
  let coordinates (p : ℂˣ × ComplexPoint Y) : ComplexPoint (Grp.X T) × ComplexPoint Y :=
    (ClosedPointAction.pointsEquiv.symm p.1, p.2)
  have hcoordinates : Continuous coordinates :=
    (continuous_rankOneTorusPoint.comp (continuous_fst :
      Continuous (Prod.fst : ℂˣ × ComplexPoint Y → ℂˣ))).prodMk continuous_snd
  let actionMap := Point.continuousMap (ModObj.smul (M := Grp.X T) (X := Y))
  have hcontinuous : Continuous (actionMap ∘ pair ∘ coordinates) :=
    actionMap.continuous.comp (hpair.comp hcoordinates)
  exact ⟨hcontinuous⟩


end HodgeAtoms
