module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.Topology.Algebra.UniformMulAction
public import Mathlib.Topology.Instances.Nat
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- The graded singular cohomology ring `H^*(F; k)` of a topological space `F` with coefficients
in a commutative ring `k`. -/
abbrev OrdinaryCohomologyRing.{u} (F : Type u) [TopologicalSpace F] (k : Type u) [CommRing k] :
    Type u :=
  DirectSum ℕ (fun n : ℕ =>
    ((TopCat.of F).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n : Type u))








end HodgeAtoms
