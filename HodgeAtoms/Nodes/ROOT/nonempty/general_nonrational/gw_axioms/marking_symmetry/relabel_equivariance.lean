module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_stack_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.DFinsupp.Encodable
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Data.DFinsupp.Multiset
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Sat.CNF.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For every smooth connected projective complex variety `Y`, integer `n ≥ 0`, homology class
`β ∈ H₂(Y(ℂ), ℤ)`, and permutation `σ ∈ Equiv.Perm (Fin n)`, the marking-relabeling isomorphism
`r_σ : M_{0,n}(Y, β) ⟶ M_{0,n}(Y, β)` sending `(C; x₁, …, xₙ; f)` to `(C; x_{σ(1)}, …, x_{σ(n)}; f)`
satisfies `ev_i ∘ r_σ = ev_{σ(i)}` for every `i : Fin n` and `(r_σ)_* [M]^{vir} = [M]^{vir}` in
the rational Chow group of `M = M_{0,n}(Y, β)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance"]
theorem relabelEquivariance
    (Y : SmoothProjectiveComplexVariety)
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let MSlice := (degreeStableMapProperty Y n β).fullsubcategory
    let M := stableMapDMRealization Y n β
    let ev := (universalCurveEvaluationsAndForgetting Y n β).2.2.2.1
    let hReindexClosed : ∀ (S : LocallyDiscrete Bᵒᵖ)
        (η : (markedMapSlicePseudofunctor Y.structureMap n).obj S),
        (degreeStableMapProperty Y n β).prop S η →
          (degreeStableMapProperty Y n β).prop S
            ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩ :=
      fun S η hη => degreeStableMapProperty_reindex Y n β (T := S) η σ hη
    ∃ (rSlice : MSlice ⟶ MSlice)
      (hApp : ∀ (S : LocallyDiscrete Bᵒᵖ),
        (rSlice.app S).toFunctor =
          markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β)
            σ hReindexClosed S)
      (r : StackOver.Hom M M),
      IsMarkedMapReindexSliceNat Y.structureMap n (degreeStableMapProperty Y n β)
        σ hReindexClosed rSlice hApp ∧
      (∀ S : B, (rSlice.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      (∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
        (r.left.app ⟨op S⟩).toFunctor.obj x = stableMapMarkingRelabeling Y n β σ x) ∧
      IsCoherentSliceComparison
        (degreeForgetfulMorphism_realization Y n β)
        (degreeForgetfulMorphism_realization Y n β) rSlice r.left ∧
      (∀ S : Scheme.{0}, (r.left.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      (∀ i : Fin n,
        liftStrongTrans.{1} rSlice ≫ ev i = ev (σ i)) ∧
      ∃ (hM : IsSeparatedDMFiniteType M)
        (hrProper : IsProperMorphismDMStacks hM hM r),
        ∀ k : ℤ,
          chowProperPushforward ℂ k hM hM r hrProper (virtualFundamentalClass Y n β k) =
            virtualFundamentalClass Y n β k := by
  classical
  dsimp only
  obtain ⟨rSlice, hApp, r, hMarked, hSliceEquiv, hRelabel, hCoh, hStackEquiv,
    hEval, hM, hrProper⟩ := relabelEquivarianceStackData Y n β σ
  refine ⟨rSlice, hApp, r, hMarked, hSliceEquiv, hRelabel, hCoh, hStackEquiv, hEval,
    hM, hrProper, ?_⟩
  exact relabelEquivarianceVirtualClass Y n β σ r hRelabel hM hrProper

end HodgeAtoms.Stack
