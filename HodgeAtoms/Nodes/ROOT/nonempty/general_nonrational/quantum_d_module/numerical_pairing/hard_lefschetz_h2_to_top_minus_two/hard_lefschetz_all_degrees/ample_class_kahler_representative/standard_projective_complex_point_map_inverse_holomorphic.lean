module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.complex_points_kahler.projectivization_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.projectivization_to_complex_point_inverse_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_comparison_complex_points_holomorphic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Data.Finsupp.Interval
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The inverse coordinate map from standard projective complex points to the sphere quotient is
holomorphic whenever the canonical map is bijective. -/
@[blueprint "standard_projective_complex_point_map_inverse_holomorphic"]
theorem standardProjectiveComplexPointMapInverseHolomorphic (n : ℕ)
    [SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom]
    (hbij : Function.Bijective (standardProjectiveComplexPointMap n)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      ((Equiv.ofBijective (standardProjectiveComplexPointMap n) hbij).symm) := by
  let P := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))
  let e := standardProjectiveComparison n
  have h1 : e.hom ≫ P.hom = Proj.projToSpec (Fin (n + 1)) ℂ :=
    IsPullback.isoPullback_hom_fst _
  have hProj : (standardProjectiveO1 n).1.hom = Proj.projToSpec (Fin (n + 1)) ℂ := by
    change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
    rw [Proj.toSpecCoeff_def]
    rfl
  have h : e.hom ≫ P.hom = (standardProjectiveO1 n).1.hom :=
    h1.trans hProj.symm
  let eOver : P ≅ (standardProjectiveO1 n).1 :=
    Over.isoMk e.symm (by
      change e.inv ≫ (standardProjectiveO1 n).1.hom = P.hom
      rw [← h, Iso.inv_hom_id_assoc])
  let lines := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
  let pmap := AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)
  let eProj : Projectivization ℂ (AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n) ≃
      ComplexPoint P :=
    Equiv.ofBijective pmap ⟨projectivization_injective n,
      AlgebraicGeometry.ComplexProjectiveSpace.surjective_projectivizationToComplexPoint⟩
  have heProj : ∀ x, eProj x = pmap x := by
    intro x
    rfl
  let eStd : ComplexPoint P ≃ ComplexPoint (standardProjectiveO1 n).1 :=
    (Point.isoMapHomeomorph eOver).toEquiv
  let eTotal := lines.toEquiv.trans (eProj.trans eStd)
  letI : ChartedSpace (Fin n → ℂ)
      (Projectivization ℂ (AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n)) :=
    Projectivization.instChartedSpace (𝕜 := ℂ) (n := n)
  letI : IsManifold 𝓘(ℂ, Fin n → ℂ) ω
      (Projectivization ℂ (AlgebraicGeometry.ComplexProjectiveSpace.CoordinateSpace n)) :=
    Projectivization.instIsManifold ω
  letI : SmoothOfRelativeDimension n P.hom := projective_space_smooth_relative_dimension n
  have h1 : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω lines.symm :=
    (complexPointsKahler_projectivizationHolomorphic n).2
  have h2 : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω eProj.symm :=
    projectivizationToComplexPointInverseHolomorphic n (hchart := rfl) eProj heProj
  let g : (standardProjectiveO1 n).1 ⟶ P := Over.homMk e.hom h
  have hinv : eOver.inv = g := by
    rfl
  have h3 : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω eStd.symm := by
    change ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (Point.map eOver.inv)
    rw [hinv]
    exact standardProjectiveComparisonComplexPointsHolomorphic n
  have hcomp : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω eTotal.symm := by
    simpa [eTotal, Equiv.symm_trans] using h1.comp (h2.comp h3)
  have hmap : ∀ x, standardProjectiveComplexPointMap n x = eTotal x := by
    intro x
    change Point.map
      (Over.homMk e.inv (by rw [← h, Iso.inv_hom_id_assoc])) (pmap (lines x)) =
      Point.map eOver.hom (eProj (lines x))
    rw [heProj]
    rfl
  have heq : Equiv.ofBijective (standardProjectiveComplexPointMap n) hbij = eTotal := by
    apply Equiv.ext
    exact hmap
  rw [heq]
  exact hcomp

end HodgeAtoms
