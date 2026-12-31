module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_inverse_holomorphic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Order.SuccPred.Fin
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The canonical map to the standard algebraic projective scheme is biholomorphic. -/
@[blueprint "standard_projective_complex_point_diffeomorph"]
theorem standardProjectiveComplexPointDiffeomorph (n : ℕ)
    [SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom] :
    ∃ e : Diffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (TauCeti.ComplexProjectiveSpace n) (ComplexPoint (standardProjectiveO1 n).1) ω,
      ∀ x, e x = standardProjectiveComplexPointMap n x := by
  let hbij := standardProjectiveComplexPointMapBijective n
  let e : Diffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
      (TauCeti.ComplexProjectiveSpace n) (ComplexPoint (standardProjectiveO1 n).1) ω :=
    { toEquiv := Equiv.ofBijective (standardProjectiveComplexPointMap n) hbij
      contMDiff_toFun := standardProjectiveComplexPointMapHolomorphic n
      contMDiff_invFun := standardProjectiveComplexPointMapInverseHolomorphic n hbij }
  refine ⟨e, ?_⟩
  intro x
  rfl

end HodgeAtoms
