module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Data.Int.Range
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.FiberBundle.Proper
public import TauCeti.Topology.FiberBundle.Separation
public import TauCeti.Topology.VectorBundle.Coordinates
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The complex singular first Chern class `c₁(L) ∈ H²(Y(ℂ); ℂ)` of an invertible sheaf `L` on a
complex scheme `Y`: the image under the change of coefficients `ℤ → ℂ` (and the identification
of `ULift ℂ` with `ℂ` coefficients) of the integral first Chern class
`TauCeti.lineFirstChernClass` of the associated topological line bundle
`topologicalLineBundleOnPoints Y L.obj`. -/
def algebraicLineBundleComplexFirstChern (Y : Over S) (L : InvertibleSheaf Y.left) :
    (TopCat.of (ComplexPoint Y)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
  let core := topologicalLineBundleOnPoints Y L.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
  singularCohomologyULiftEquiv ℂ (TopCat.of (ComplexPoint Y)) 2
    ((singularCoefficientChange (Int.castRingHom ℂ) (TopCat.of (ComplexPoint Y))).1.2 2
      (TauCeti.lineFirstChernClass ℂ core.Fiber (Module.finrank_self ℂ)))





end HodgeAtoms
