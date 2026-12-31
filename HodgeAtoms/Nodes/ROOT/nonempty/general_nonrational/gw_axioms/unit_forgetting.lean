module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.intrinsic_cone_pullback
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import Mathlib.Algebra.Group.Action.Option
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.FinEnum.Option
import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.Sigma.Interval
import Mathlib.Topology.List
import Mathlib.Topology.Order.WithTop

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

open scoped TensorProduct DirectSum

universe u

namespace HodgeAtoms






end HodgeAtoms

namespace HodgeAtoms.Stack






/-- The first-marking stabilization pulls back the virtual class and pushes the new class
to zero. Every proper evaluation through the surviving markings therefore has zero
pushforward, which gives the vanishing with a unit insertion. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting"]
theorem unitForgetting
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let g := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∃ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
      (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 1)
      (proper : IsProperMorphismDMStacks hM' hM g),
      (∀ k : ℤ,
        rationalChowFlatPullback hM' hM g flat 1 pure k (virtualFundamentalClass Y n β k) =
          virtualFundamentalClass Y (n + 1) β (k + 1)) ∧
      (∀ (P : StackOver (Spec (.of ℂ))) (hP : IsSeparatedDMFiniteType P)
        (ev : StackOver.Hom M P) (hEv : IsProperMorphismDMStacks hM hP ev) (k : ℤ),
        let evaluation : StackOver.Hom M' P := show M'.toOver ⟶ P.toOver from g ≫ ev
        let hEvaluation := dmStackProperComposition hM' hM hP g ev proper hEv
        chowProperPushforward ℂ k hM' hP evaluation hEvaluation
          (virtualFundamentalClass Y (n + 1) β k) = 0) ∧
      (let Yn := schemePower Y.over n
       let Yn1 := schemePower Y.over (n + 1)
       let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
       let P' : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn1.left, schemeStackMap Yn1.hom⟩
       let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
       let ev' : StackOver.Hom M' P' := evaluationProductMorphism Y (n + 1) β
       ∃ (hP : IsSeparatedDMFiniteType P) (hEv : IsProperMorphismDMStacks hM hP ev)
         (drop : StackOver.Hom P' P),
         drop.left = schemeStackMap (schemePowerDropFirst Y.over n).left ∧
         (show M'.toOver ⟶ P.toOver from g ≫ ev) = (show M'.toOver ⟶ P.toOver from ev' ≫ drop) ∧
         (∀ k : ℤ,
           chowProperPushforward ℂ k hM' hP (show M'.toOver ⟶ P.toOver from g ≫ ev)
             (dmStackProperComposition hM' hM hP g ev proper hEv)
             (virtualFundamentalClass Y (n + 1) β k) = 0) ∧
         ∀ γ : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          primaryCorrelator Y (n + 1) β (Fin.cases 1 γ) = 0) := by
  intro M M' g
  obtain ⟨hM, hM', flat, pure, proper, pullbackVFC⟩ :=
    stableMapFirstMarkingVirtualClass Y n β hStable
  obtain ⟨properChow, pushPull⟩ :=
    chowProperPushforward_flatPullback_positive hM' hM g proper flat 1 Nat.one_pos pure
  have vanishes (k : ℤ) :
      chowProperPushforward ℂ k hM' hM g properChow
        (virtualFundamentalClass Y (n + 1) β k) = 0 := by
    have h := pushPull (k - 1) (virtualFundamentalClass Y n β (k - 1))
    rw [pullbackVFC (k - 1)] at h
    exact Eq.mp (congrArg (fun j : ℤ =>
      chowProperPushforward ℂ j hM' hM g properChow
        (virtualFundamentalClass Y (n + 1) β j) = 0)
      (show k - 1 + (1 : ℤ) = k by omega)) h
  have through (P : StackOver (Spec (.of ℂ))) (hP : IsSeparatedDMFiniteType P)
      (ev : StackOver.Hom M P) (hEv : IsProperMorphismDMStacks hM hP ev) (k : ℤ) :
      chowProperPushforward ℂ k hM' hP (show M'.toOver ⟶ P.toOver from g ≫ ev)
        (dmStackProperComposition hM' hM hP g ev properChow hEv)
        (virtualFundamentalClass Y (n + 1) β k) = 0 := by
    rw [(chowProperPushforward_comp ℂ k hM' hM hP g ev properChow hEv).2]
    simp [vanishes]
  refine ⟨hM, hM', flat, pure, properChow, pullbackVFC, through, ?_⟩
  intro Yn Yn1 P P' ev ev'
  have props := schemePower_projective_integral Y n
  have props' := schemePower_projective_integral Y (n + 1)
  let _ : LocallyOfFiniteType Yn.hom := props.2.2.2.1
  let _ : IsSeparated Yn.hom := props.2.2.2.2.1
  let _ : QuasiCompact Yn.hom := props.2.2.2.2.2
  let _ : LocallyOfFiniteType Yn1.hom := props'.2.2.2.1
  let _ : IsSeparated Yn1.hom := props'.2.2.2.2.1
  let _ : QuasiCompact Yn1.hom := props'.2.2.2.2.2
  let _ : IsProjective Yn1.hom := props'.2.2.1
  have hP : IsSeparatedDMFiniteType P := schemeStackOver_dm_ft Yn
  have hP' : IsSeparatedDMFiniteType P' := schemeStackOver_dm_ft Yn1
  have hMProper := (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  have hM'Proper := (stableMapDMRealization_properties.{0} Y (n + 1) β).2.2.2.2.2
  have evProper := properDMStack_hom_isProper hM hP hMProper ev
  have ev'Proper := properDMStack_hom_isProper hM' hP' hM'Proper ev'
  obtain ⟨drop, drop_eq, factor⟩ := firstMarkingStabilization_evaluationProduct Y n β hStable
  have dropProper := properDMStack_hom_isProper hP' hP (schemeStackOver_isProper Yn1) drop
  refine ⟨hP, evProper, drop, drop_eq, factor, through P hP ev evProper, ?_⟩
  apply primaryCorrelator_unit_of_projectedChowZero Y n β hM' hP hP' ev'Proper drop drop_eq dropProper
  intro k
  have hz := through P hP ev evProper k
  exact Eq.mp (congrArg (fun p =>
    ∀ hp : IsProperMorphismDMStacks hM' hP p,
      chowProperPushforward ℂ k hM' hP p hp (virtualFundamentalClass Y (n + 1) β k) = 0)
    factor) (fun _ => hz) _

end HodgeAtoms.Stack
