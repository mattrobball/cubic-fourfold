module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
public import Mathlib.Algebra.Group.Equiv.Finite
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Nat.Upto
public import Mathlib.ModelTheory.Basic
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)




/-- The Seidel variety `E_k(Y)`: a smooth projective variety with an algebraic action of the
rank-two torus, whose complex points are the Seidel space, and which is the quotient of
`Y × (𝔸² ∖ 0)` by a smooth surjective morphism `(y, v) ↦ [y, v]`. -/
@[blueprint "seidel_variety"]
structure SeidelVariety (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] where
  /-- The underlying smooth projective variety. -/
  variety : SmoothProjectiveComplexVariety
  /-- The algebraic action of the rank-two torus. -/
  action : ModObj (T₂).X variety.over
  /-- The identification of the complex points with the Seidel space. -/
  points : SeidelSpace k (ComplexPoint Y.over) ≃ₜ ComplexPoint variety.over
  /-- The quotient morphism. -/
  quotient : puncturedPlane ⊗ Y.over ⟶ variety.over
  smooth : Smooth quotient.left
  surjective : Surjective quotient.left
  quotient_points : ∀ (u : ComplexPoint puncturedPlane) (y : ComplexPoint Y.over) (v : SeidelVector),
    (∀ i, v.val i = puncturedPlaneCoordinate u i) →
      Point.map quotient (lift u y) = points (seidelMk k v y)
  action_points :
    letI : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint variety.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    ∀ (h : 𝟙_ (Over S) ⟶ (T₂).X) (x : SeidelSpace k (ComplexPoint Y.over)),
      points ((fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (sigma := ULift.{0} Bool) (ClosedPointAction.baseIso.hom ≫ h) ⟨i⟩) • x) = h • points x


section









end

end HodgeAtoms
