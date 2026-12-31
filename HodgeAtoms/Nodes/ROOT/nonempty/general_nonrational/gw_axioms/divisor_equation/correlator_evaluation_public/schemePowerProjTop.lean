module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
import Mathlib.AlgebraicTopology.DoldKan.Compatibility
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Henselian
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack



/-- The coordinate projections `Y(ℂ)ⁿ → Y(ℂ)` for any scheme `Y` over `Spec ℂ`. -/
def schemePowerProjTop (Y : Over (Spec (.of ℂ))) (n : ℕ) (i : Fin n) :
    TopCat.of (ComplexPoint (schemePower Y n)) ⟶ TopCat.of (ComplexPoint Y) :=
  complexAnalytification.map
    (Over.homMk (WidePullback.π (fun _ : Fin n => Y.hom) i)
      (WidePullback.π_arrow (fun _ : Fin n => Y.hom) i))








end HodgeAtoms.Stack
