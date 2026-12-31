module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Data.Bundle
import Mathlib.Geometry.Manifold.StructureGroupoid
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-! Canonical coefficient image, using the existing integral model comparison and coefficient map and TC's regular coefficient objects. Every degree map preserves values on singular simplices.
Reference: Hatcher, Algebraic Topology, §3.1. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class"]
def complexIntegralClass (X : TopCat.{0}) (k : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℤ X k) :
    X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k := by
  let q := (integralCoefficientMap X k).hom ((cochainModelComparison ℤ X k).hom a)
  let qLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ X).1 k).inv q
  let cLift := (rationalToComplexBettiCoefficients X).val.2.1 k qLift
  exact (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ X).1 k).hom cLift

end HodgeAtoms
