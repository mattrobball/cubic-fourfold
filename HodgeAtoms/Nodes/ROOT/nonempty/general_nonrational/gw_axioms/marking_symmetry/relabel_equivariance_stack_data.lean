module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_comparison
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.ModelTheory.Bundled
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Grade
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Separation.CompletelyRegular
public import Std.Sat.CNF.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The slice reindexing for a marking permutation extends to a coherent proper endomorphism
of the realized stable-map stack, with the expected action on evaluations. -/
@[blueprint "relabel_equivariance_stack_data"]
theorem relabelEquivarianceStackData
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
      ∃ (hM : IsSeparatedDMFiniteType M),
        IsProperMorphismDMStacks hM hM r := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro B MSlice M ev hReindexClosed
  obtain ⟨rSlice, hApp, r, hNat, hObj, hCoh, hSliceEquiv, hREquiv, hEvIso⟩ :=
    stableMapRelabelingComparison Y n β σ hReindexClosed
  refine ⟨rSlice, hApp, r, hNat, hSliceEquiv, hObj, hCoh, hREquiv, ?_, ?_⟩
  · intro i
    haveI : ∀ T, CategoryTheory.IsDiscrete ↑((universalTargetCodomain Y).obj T) := by
      intro T
      haveI hFib : CategoryTheory.IsDiscrete
          ↑((schemeStack Y.scheme).toSchPseudofunctor.obj ⟨op T.as.unop.left⟩) := by
        change CategoryTheory.IsDiscrete ↑((TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
          ⟨yoneda.obj Y.scheme,
            (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).2
              (CategoryTheory.GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩).toSchPseudofunctor.obj ⟨op T.as.unop.left⟩)
        infer_instance
      change CategoryTheory.IsDiscrete
        (ULiftHom.{1} ↑((schemeStack Y.scheme).toSchPseudofunctor.obj ⟨op T.as.unop.left⟩))
      refine ⟨?_, ?_⟩
      · intro X Z
        exact inferInstanceAs (Subsingleton (ULift.{1} (ULiftHom.objDown X ⟶ ULiftHom.objDown Z)))
      · intro X Z f
        exact CategoryTheory.IsDiscrete.eq_of_hom
          (C := ↑((schemeStack Y.scheme).toSchPseudofunctor.obj ⟨op T.as.unop.left⟩)) f.down
    obtain ⟨e⟩ := hEvIso i
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete e
  · refine ⟨stableMapDMRealization_dm Y n β, ?_⟩
    exact properDMStack_hom_isProper _ _
      (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2 r

end HodgeAtoms.Stack
