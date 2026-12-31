module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_factor
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.Range
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.GroupTheory.Finiteness

public noncomputable section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial

/-- The descendant correlators `⟨a_1 ψ^{b_1}, …, a_n ψ^{b_n}⟩_{0,n}` of `Y` twisted by the inverse
equivariant Euler class of a vector bundle `V = ⨁_α V_α` with nonzero weights `α ∈ W`, with values
in `ℂ[λ, λ⁻¹]` (`T` is `λ`) and multilinear in `a_i ∈ H^*(Y(ℂ), ℂ)`. The first component is the
correlator of a homology class `β`: the virtual integral of `∏ ev_i^*(a_i) ψ_i^{b_i}` against
`e_T(Rπ_* f^* V)⁻¹ = ∏_α (α λ)^{-R_α} ∑_j λ^{-j} c_j(Rπ_* f^* V)`, computed as the factor
`∏_α (α λ)^{-R_α}` times the correlator twisted by the operations `∑_j λ^{-j} c_j`. The second is
the correlator of a numerical class, the sum over the represented homology classes in it. -/
@[blueprint "inverse_euler_twisted_correlator"]
def inverseEulerTwistedCorrelator
    (Y : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf Y.scheme) (n : ℕ) (b : Fin n → ℕ) :
    (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over) →
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        ℂ[T;T⁻¹]) ×
    (effectiveNumericalCurveClasses Y.structureMap →
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        ℂ[T;T⁻¹]) := by
  classical
  let fixedClass
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        ℂ[T;T⁻¹] :=
    ((LinearMap.mulLeft ℂ
        (AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom (inverseEulerRankFactor β W V) :
          ℂ[T;T⁻¹])).comp
      (Polynomial.aeval (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹])).toLinearMap).compMultilinearMap
        ((qrrTwistedCorrelator Y W hW V n b).1 β)
  exact ⟨fixedClass, fun d =>
    ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset, fixedClass β⟩

end HodgeAtoms
