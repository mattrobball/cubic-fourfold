module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkDegree
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Graded
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.Data.DFinsupp.FiniteInfinite
import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Data.DFinsupp.Multiset
import Mathlib.Data.FinEnum.Option
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.FunLike.Fintype
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.ContinuousMap.LocallyConvex
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.List
import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.WithTop
import TauCeti.Algebra.Homology.Monoidal.Braiding
import TauCeti.Topology.VectorBundle.Coordinates

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- For homogeneous classes `φ_i`, the class `λ^k φ_i` is homogeneous of degree `deg φ_i + 2k`. -/
@[blueprint "equivariant_bulk_class_homogeneous"]
theorem equivariantBulkClass_homogeneous (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {L : ℕ}
    (φ : Fin (L + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (degree : Fin (L + 1) → ℕ)
    (hφ : ∀ j k, k ≠ degree j → φ j k = 0) (a : {a : ℕ // 0 < a}) (q : ℕ)
    (hq : q ≠ equivariantBulkDegree degree a) : (equivariantBulkClass Y φ a) q = 0 := by
  classical
  let A : ℕ → Type := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) k : Type)
  have hof : φ (equivariantBulkIndex L a).1 =
      DirectSum.of A (degree (equivariantBulkIndex L a).1)
        (φ (equivariantBulkIndex L a).1 (degree (equivariantBulkIndex L a).1)) := by
    refine DFinsupp.ext fun k => ?_
    by_cases h : k = degree (equivariantBulkIndex L a).1
    · subst h
      exact (DirectSum.of_eq_same (β := A) _ _).symm
    · exact (hφ _ k h).trans (DirectSum.of_eq_of_ne (β := A) _ _ _ h).symm
  obtain ⟨l, hl⟩ : ∃ l : A 2, borelLambda (ComplexPoint Y.over) ℂ = DirectSum.of A 2 l := ⟨_, rfl⟩
  rw [equivariantBulkClass, hof, hl, DirectSum.ofPow, DirectSum.of_mul_of]
  refine DirectSum.of_eq_of_ne _ _ _ ?_
  rw [equivariantBulkDegree] at hq
  simp only [smul_eq_mul]
  omega

end HodgeAtoms
