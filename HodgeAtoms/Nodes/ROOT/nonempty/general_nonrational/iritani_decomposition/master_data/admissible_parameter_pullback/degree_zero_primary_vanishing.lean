module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing.degree_zero_fiber_constant
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing.evaluation_image_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.FinEnum.Option
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Sigma.Interval
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Order.Module
import Mathlib.Topology.List
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular

open HodgeAtoms.Stack HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- For an ample line bundle of degree zero on a smooth projective complex variety, the
proper evaluation pushforward of the genus-zero virtual class and all primary correlators
vanish when there are at least four markings. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing"]
theorem degree_zero_primary_vanishing
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.over.left)
    (hL : HodgeAtoms.IsAmple Y.over.left L)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hn : 4 ≤ n) :
    let d := Classical.choose
      (AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension Y.structureMap)
    letI : SmoothOfRelativeDimension d Y.structureMap := Classical.choose_spec
      (AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology Y.over
    (hdegree : ((TopCat.of (ComplexPoint Y.over)).integralKronecker 2
        (((TopCat.of (ComplexPoint Y.over)).integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass Y.over d L))))
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 β) = 0) →
    let M := stableMapDMRealization Y n β
    let Yn := schemePower Y.over n
    let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
    (∃ (hM : IsSeparatedDMFiniteType M) (hP : IsSeparatedDMFiniteType P),
      ∃ evProper : IsProperMorphismDMStacks hM hP ev,
        (∀ k : ℤ, chowProperPushforward ℂ k hM hP ev evProper
          (virtualFundamentalClass Y n β k) = 0)) ∧
    primaryCorrelator Y n β = 0 := by
  intro d hdegree
  have _ : SmoothOfRelativeDimension d Y.structureMap := Classical.choose_spec
    (AlgebraicGeometry.Smooth.exists_smoothOfRelativeDimension Y.structureMap)
  have _ : SecondCountableTopology (ComplexPoint Y.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology Y.over
  let M := stableMapDMRealization Y n β
  let Yn := schemePower Y.over n
  let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
  have hYnProps := schemePower_projective_integral Y n
  have _ : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
  have _ : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
  have _ : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
  obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ := stableMapDMRealization_properties.{0} Y n β
  have hM : IsSeparatedDMFiniteType M := ⟨hMdm, hMsep, hMft⟩
  have hP : IsSeparatedDMFiniteType P := schemeStackOver_dm_ft Yn
  have evProper : IsProperMorphismDMStacks hM hP ev :=
    properDMStack_hom_isProper hM hP hMprop ev
  have hvanish : ∀ k : ℤ, chowProperPushforward ℂ k hM hP ev evProper
      (virtualFundamentalClass Y n β k) = 0 := by
    by_cases hEmpty :
        IsEmpty ((degreeStableMapProperty Y n β).prop
          ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩).FullSubcategory
    · have _ : IsEmpty (StackPoints M.X) :=
        stableMap_points_empty_of_no_complex_family Y n β hEmpty
      intro k
      have hzk : virtualFundamentalClass Y n β k = 0 :=
        @Subsingleton.elim _ (rationalChowGroup_subsingleton_of_isEmpty M.X k) _ _
      rw [hzk, map_zero]
    · rw [not_isEmpty_iff] at hEmpty
      obtain ⟨ξ₀⟩ := hEmpty
      have hβ0 : β = 0 :=
        (degreeZero_fiber_constant Y n L hL β d hdegree ξ₀).1
      have hEvalConst :
          ∀ (ξ : letI := degreeStableMapProperty_isClosed Y n β
              (degreeStableMapProperty Y n β).fullsubcategory.obj
                ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩),
            ∃ y₀ : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Y.over,
              ∀ i : Fin n,
                Over.homMk
                  (ULift.down (ULiftHom.objDown.{1, 1}
                    (((evaluationMorphisms Y n β i).app
                      ⟨op (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))⟩).toFunctor.obj ξ))).as
                  (eval_comp_structureMap Y n β _ ξ i) = y₀ := by
        intro ξ
        obtain ⟨y₀, hy₀⟩ := (degreeZero_fiber_constant Y n L hL β d hdegree ξ).2
        refine ⟨y₀, fun i => ?_⟩
        rw [← hy₀ i]
        apply Over.OverMorphism.ext
        exact (HodgeAtoms.degreeEvaluationOver_left_eq_eval Y n β
          (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) i ξ).symm
      let D : ℤ := (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β + (n : ℤ) - 3
      have hD_eq : D = (d : ℤ) + (n : ℤ) - 3 := by
        simp only [D, hβ0, map_zero, add_zero]
      intro k
      by_cases hk : k = D
      · subst hk
        have hcycle0 : cyclePushforward hM hP ev evProper D = 0 := by
          rw [cyclePushforward_eq]
          apply LinearMap.ext
          intro c
          change Finsupp.linearCombination ℚ _ c = 0
          rw [Finsupp.linearCombination_apply]
          refine Finset.sum_eq_zero fun w _ => ?_
          have hdim_le :
              (Classical.choose (reducedImageFactorization hM hP ev evProper w.1)).dimension ≤
                (d : WithBot ℕ∞) :=
            evaluation_image_dimension_le Y n (by omega) β d hEvalConst hM hP evProper w.1
          have hne_dim :
              ¬ ((Classical.choose (reducedImageFactorization hM hP ev evProper w.1)).dimension =
                WithBot.some (Int.toNat D : ℕ∞) ∧ 0 ≤ D) := by
            rintro ⟨heq, _⟩
            rw [heq] at hdim_le
            have hnat : Int.toNat D ≤ d := by
              exact_mod_cast hdim_le
            omega
          simp only [dite_eq_right hne_dim, smul_zero]
        unfold chowProperPushforward
        dsimp only [LinearMap.comp_apply]
        have hmapQ : (rationalEquivalenceSubspace ℂ M hM D).mapQ
            (rationalEquivalenceSubspace ℂ P hP D)
            (cyclePushforward hM hP ev evProper D)
            (by
              rw [rationalEquivalenceSubspace_eq]
              apply Submodule.span_le.mpr
              rintro _ ⟨W, hW, ν, f, rfl⟩
              exact principal_divisor_pushforward hM hP ev evProper D W hW ν f) = 0 := by
          apply (rationalEquivalenceSubspace ℂ M hM D).quot_hom_ext
          intro α
          change (rationalEquivalenceSubspace ℂ P hP D).mkQ
            (cyclePushforward hM hP ev evProper D α) = 0
          rw [hcycle0, LinearMap.zero_apply, map_zero]
        rw [hmapQ, LinearMap.zero_apply, map_zero]
      · have hzk : virtualFundamentalClass Y n β k = 0 :=
          virtualFundamentalClass_expectedSupport Y n β k hk
        rw [hzk, map_zero]
  refine ⟨⟨hM, hP, evProper, hvanish⟩, ?_⟩
  unfold primaryCorrelator
  dsimp only
  split
  · rfl
  · rename_i m hm
    refine MultilinearMap.ext fun γ => ?_
    have hpush : chowProperPushforward ℂ (m : ℤ) hM hP ev evProper
        (virtualFundamentalClass Y n β (m : ℤ)) = 0 := hvanish (m : ℤ)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, _root_.zero_apply]
    erw [hpush]
    simp only [map_zero]

end HodgeAtoms
