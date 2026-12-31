module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.AlgebraicGeometry.Scheme.Normal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If `S` is a normal integral scheme of dimension `k + 1`, separated and of finite type over a
field, then a point `y` of `S` that is not `k`-dimensional has codimension different from one, so
the scheme principal cycle `AlgebraicCycle.div` of the image of any unit of the rational-function
ring at a stack point vanishes at `y`. -/
@[blueprint "normal_scheme_stack_scheme_div_eq_zero_off_dimension_k"]
theorem normalSchemeStack_schemeDiv_eq_zero_offDimensionK {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (hS_dim : topologicalKrullDim S = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ξ : StackPoints
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
    (b : functionField
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ ≃+*
      S.functionField) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
    ∀ (g : (functionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ)ˣ)
      (y : S),
      y ∉ Chow.pointsOfDimension S k →
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map b.toMonoidHom g) y = 0 := by
  have := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
  intro g y hy
  lift k to ℕ using hk
  have hdim : topologicalKrullDim S = (k + 1 : ℕ) := by
    rw [hS_dim, ite_eq_left (by positivity)]
    norm_cast
  rw [AlgebraicCycle.div_apply]
  refine Scheme.ord_eq_zero_of_coheight_neq_one (fun h ↦ hy ?_) _
  simpa using (Chow.coheight_eq_one_iff_mem_pointsOfDimension K hdim).mp h

end HodgeAtoms.Stack
