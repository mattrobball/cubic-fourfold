module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_divisor_pairing
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open AlgebraicTopology.Singular
open CategoryTheory.Limits
open scoped DirectSum Classical
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The pairing of the external cup product of classes on `Y` with the evaluation pushforward
of a Chow class `z` on `M_{0,n}(Y, β)`. -/
noncomputable def descendantPairing
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (d : ℕ)
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (z : rationalChowGroup (stableMapDMRealization Y n β).X (d : ℤ)) : ℚ :=
  mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
    ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) (2 * d))
    (Stack.evaluationCycleClass Y n β d z)

/-- The pairing `descendantPairing` is additive in the Chow class, and vanishes at zero. -/
theorem descendantPairing_sum_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (d : ℕ)
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    descendantPairing Y n β d γ 0 = 0 ∧
    ∀ {ι : Type} (s : Finset ι)
      (f : ι → rationalChowGroup (stableMapDMRealization Y n β).X (d : ℤ)),
      descendantPairing Y n β d γ (∑ i ∈ s, f i) =
        ∑ i ∈ s, descendantPairing Y n β d γ (f i) := by
  classical
  let A := rationalChowGroup (stableMapDMRealization Y n β).X (d : ℤ)
  have hEadd : ∀ a b : A, Stack.evaluationCycleClass Y n β d (a + b) =
      Stack.evaluationCycleClass Y n β d a + Stack.evaluationCycleClass Y n β d b := by
    intro a b
    unfold Stack.evaluationCycleClass
    dsimp only
    rw [map_add, map_add, map_add]
  have hEzero : Stack.evaluationCycleClass Y n β d 0 = 0 := by
    unfold Stack.evaluationCycleClass
    dsimp only
    rw [map_zero, map_zero, map_zero]
  have hpair0 : descendantPairing Y n β d γ 0 = 0 := by
    unfold descendantPairing
    dsimp only
    rw [hEzero, map_zero]
  have hpairadd : ∀ a b : A, descendantPairing Y n β d γ (a + b) =
      descendantPairing Y n β d γ a + descendantPairing Y n β d γ b := by
    intro a b
    unfold descendantPairing
    dsimp only
    rw [hEadd, map_add]
  refine ⟨hpair0, ?_⟩
  intro ι s f
  let φ : A →+ ℚ :=
    { toFun := fun z => descendantPairing Y n β d γ z
      map_zero' := hpair0
      map_add' := hpairadd }
  exact map_sum φ f s

/-- The projection formula for the descendant pairing along the first-marking forgetful
morphism: inserting the unit at the new marking pairs the pushforward to the pairing without
it. -/
theorem descendantPairing_projection
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (d : ℕ) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let q := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
      (flat : IsFlatMorphismDMStacks q.left)
      (pure : IsPureRelativeDimensionDMStacks q.left 1)
      (proper : IsProperMorphismDMStacks hM' hM q)
      (z : rationalChowGroup M'.X (d : ℤ)),
      descendantPairing Y (n + 1) β d (Fin.cons 1 α) z =
        descendantPairing Y n β d α
          (chowProperPushforward ℂ (d : ℤ) hM' hM q proper z) := by
  intro M M' q hM hM' flat pure proper z
  classical
  let Yn := schemePower Y.over n
  let Yn1 := schemePower Y.over (n + 1)
  let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  let P' : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn1.left, schemeStackMap Yn1.hom⟩
  let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
  let ev' : StackOver.Hom M' P' := evaluationProductMorphism Y (n + 1) β
  obtain ⟨hM0, hM'0, flat0, pure0, proper0, _, _, hfac⟩ := unitForgetting Y n β hStable
  obtain ⟨hP, hEv, drop, drop_eq, factor, _, _⟩ := hfac
  have props := schemePower_projective_integral Y n
  have props' := schemePower_projective_integral Y (n + 1)
  letI : AlgebraicGeometry.IsIntegral Yn.left := props.1
  letI : IsLocallyNoetherian Yn.left := props.2.1
  letI : IsProjective Yn.hom := props.2.2.1
  letI : LocallyOfFiniteType Yn.hom := props.2.2.2.1
  letI : IsSeparated Yn.hom := props.2.2.2.2.1
  letI : QuasiCompact Yn.hom := props.2.2.2.2.2
  letI : AlgebraicGeometry.IsIntegral Yn1.left := props'.1
  letI : IsLocallyNoetherian Yn1.left := props'.2.1
  letI : IsProjective Yn1.hom := props'.2.2.1
  letI : LocallyOfFiniteType Yn1.hom := props'.2.2.2.1
  letI : IsSeparated Yn1.hom := props'.2.2.2.2.1
  letI : QuasiCompact Yn1.hom := props'.2.2.2.2.2
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : Yn1.left.Over (Spec (.of ℂ)) := ⟨Yn1.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  letI : LocallyOfFiniteType (Yn1.left ↘ Spec (.of ℂ)) := props'.2.2.2.1
  let p := schemePowerDropFirst Y.over n
  have hProperComp : IsProper (p.left ≫ Yn.hom) := by
    rw [Over.w p]
    infer_instance
  letI : IsProper p.left := IsProper.of_comp p.left Yn.hom
  let pTop : TopCat.of (ComplexPoint Yn1) ⟶ TopCat.of (ComplexPoint Yn) :=
    complexAnalytification.map p
  have hP' : IsSeparatedDMFiniteType P' := schemeStackOver_dm_ft Yn1
  have hMProper := (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  have hM'Proper := (stableMapDMRealization_properties.{0} Y (n + 1) β).2.2.2.2.2
  have hEv' : IsProperMorphismDMStacks hM' hP' ev' :=
    properDMStack_hom_isProper hM' hP' hM'Proper ev'
  have hDrop : IsProperMorphismDMStacks hP' hP drop :=
    properDMStack_hom_isProper hP' hP (schemeStackOver_isProper Yn1) drop
  let pushed : rationalChowGroup P'.X (d : ℤ) :=
    chowProperPushforward ℂ (d : ℤ) hM' hP' ev' hEv' z
  have hE : homologyMap ℚ (2 * d) pTop
      (Stack.evaluationCycleClass Y (n + 1) β d z) =
      Stack.evaluationCycleClass Y n β d
        (chowProperPushforward ℂ (d : ℤ) hM' hM q proper z) := by
    unfold Stack.evaluationCycleClass
    dsimp only
    have hChow1 :
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn1.left (d : ℤ)).choose.toAddMonoidHom =
          chowGroupSchemeStackHom ℂ Yn1.left (d : ℤ) :=
      chowGroupSchemeStackHom_eq_of_compat ℂ Yn1.left (d : ℤ) _
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn1.left (d : ℤ)).choose_spec
    have hChow0 :
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (d : ℤ)).choose.toAddMonoidHom =
          chowGroupSchemeStackHom ℂ Yn.left (d : ℤ) :=
      chowGroupSchemeStackHom_eq_of_compat ℂ Yn.left (d : ℤ) _
        (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (d : ℤ)).choose_spec
    rw [← hChow1, ← hChow0]
    let e1 := (exists_addEquiv_chowGroup_schemeStack ℂ Yn1.left (d : ℤ)).choose
    let e0 := (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (d : ℤ)).choose
    have hAgree := schemeStack_chowProperPushforward ℂ Yn1 Yn p (d : ℤ)
      hP' hP drop drop_eq hDrop pushed
    have hpush_eq :
        chowProperPushforward ℂ (d : ℤ) hM' hP
          (show M'.toOver ⟶ P.toOver from ev' ≫ drop)
          (dmStackProperComposition hM' hP' hP ev' drop hEv' hDrop) z =
        chowProperPushforward ℂ (d : ℤ) hM' hP
          (show M'.toOver ⟶ P.toOver from q ≫ ev)
          (dmStackProperComposition hM' hM hP q ev proper hEv) z := by
      refine Eq.mp (congrArg (fun r =>
          ∀ hp : IsProperMorphismDMStacks hM' hP r,
            chowProperPushforward ℂ (d : ℤ) hM' hP r hp z =
              chowProperPushforward ℂ (d : ℤ) hM' hP
                (show M'.toOver ⟶ P.toOver from q ≫ ev)
                (dmStackProperComposition hM' hM hP q ev proper hEv) z)
        factor) (fun _ => rfl) _
    have hcomp1 := LinearMap.congr_fun
      (chowProperPushforward_comp ℂ (d : ℤ) hM' hP' hP ev' drop hEv' hDrop).2 z
    have hcomp2 := LinearMap.congr_fun
      (chowProperPushforward_comp ℂ (d : ℤ) hM' hM hP q ev proper hEv).2 z
    have hdrop_push :
        chowProperPushforward ℂ (d : ℤ) hP' hP drop hDrop
          (chowProperPushforward ℂ (d : ℤ) hM' hP' ev' hEv' z) =
          chowProperPushforward ℂ (d : ℤ) hM hP ev hEv
            (chowProperPushforward ℂ (d : ℤ) hM' hM q proper z) :=
      hcomp1.symm.trans (hpush_eq.trans hcomp2)
    have hArg :
        TensorProduct.map LinearMap.id
            (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap
            (LinearMap.lTensor ℚ e1.toAddMonoidHom.toIntLinearMap pushed) =
          LinearMap.lTensor ℚ e0.toAddMonoidHom.toIntLinearMap
            (chowProperPushforward ℂ (d : ℤ) hM hP ev hEv
              (chowProperPushforward ℂ (d : ℤ) hM' hM q proper z)) := by
      calc
        TensorProduct.map LinearMap.id
            (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap
            (LinearMap.lTensor ℚ e1.toAddMonoidHom.toIntLinearMap pushed)
          = LinearMap.lTensor ℚ e0.toAddMonoidHom.toIntLinearMap
              (chowProperPushforward ℂ (d : ℤ) hP' hP drop hDrop pushed) := hAgree.symm
        _ = _ := by
          rw [show chowProperPushforward ℂ (d : ℤ) hP' hP drop hDrop pushed =
              chowProperPushforward ℂ (d : ℤ) hP' hP drop hDrop
                (chowProperPushforward ℂ (d : ℤ) hM' hP' ev' hEv' z) from rfl]
          rw [hdrop_push]
    have hproj := HodgeAtoms.projectiveCycleClass_proper_pushforward Yn1 Yn p d
      (LinearMap.lTensor ℚ e1.toAddMonoidHom.toIntLinearMap pushed)
    dsimp only [pTop, Yn, Yn1, e1, e0, pushed, ev, ev'] at hproj ⊢
    exact hproj.symm.trans
      (congrArg (HodgeAtoms.projectiveCycleClass Yn (d : ℤ)) hArg)
  unfold descendantPairing
  dsimp only
  let f : Fin n → (TopCat.of (ComplexPoint Yn) ⟶ TopCat.of (ComplexPoint Y.over)) :=
    Stack.schemePowerProjTop Y.over n
  let f' : Fin (n + 1) →
      (TopCat.of (ComplexPoint Yn1) ⟶ TopCat.of (ComplexPoint Y.over)) :=
    Stack.schemePowerProjTop Y.over (n + 1)
  have hf : (fun i : Fin n => f' i.succ) = fun i => pTop ≫ f i := by
    funext i
    dsimp only [f, f', pTop, p]
    have hp : schemePowerDropFirst Y.over n ≫
        Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) =
        Over.homMk (WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) i.succ)
          (WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) i.succ) := by
      apply Over.OverMorphism.ext
      exact WidePullback.lift_π (fun _ : Fin n => Y.over.hom) _ _ _ i
    exact (congrArg complexAnalytification.map hp.symm).trans
      (complexAnalytification.map_comp (schemePowerDropFirst Y.over n)
        (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)))
  have hcons := externalCupProduct_cons ℚ pTop n f f' hf 1 α
  have hW : externalCupProduct ℚ (n + 1) f' (Fin.cons 1 α) =
      ordinaryCohomologyPullback ℚ pTop.hom (externalCupProduct ℚ n f α) := by
    rw [hcons]
    have h1 : ordinaryCohomologyPullback ℚ (f' 0).hom
        (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) = 1 :=
      map_one (ordinaryCohomologyPullback ℚ (f' 0).hom)
    rw [h1, one_mul]
  have hWcomp : (externalCupProduct ℚ (n + 1) f' (Fin.cons 1 α)) (2 * d) =
      TopCat.singularCohomologyMap pTop (2 * d)
        ((externalCupProduct ℚ n f α) (2 * d)) := by
    rw [hW]
    exact HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℚ pTop
      (externalCupProduct ℚ n f α) (2 * d)
  rw [hWcomp]
  rw [HodgeAtoms.mixedKroneckerPairing_naturality ℚ pTop (2 * d)
    ((externalCupProduct ℚ n f α) (2 * d))
    (Stack.evaluationCycleClass Y (n + 1) β d z)]
  rw [hE]

/-- A general transport identity for projective cycle classes along a degree equality. -/
theorem projectiveCycleClass_cast_heq
    (Y : SmoothProjectiveComplexVariety) (n d : ℕ)
    [AlgebraicGeometry.IsIntegral (schemePower Y.over n).left]
    [IsLocallyNoetherian (schemePower Y.over n).left]
    [IsProjective (schemePower Y.over n).hom]
    [LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ))]
    (j : ℤ)
    (x : TensorProduct ℤ ℚ
      (TauCeti.AlgebraicGeometry.Chow.ChowGroup (schemePower Y.over n).left j))
    (hj : j = Int.ofNat d) :
    HEq (show AlgebraicTopology.Singular.Homology ℚ
          (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d) from by
        simpa only [hj] using HodgeAtoms.projectiveCycleClass (schemePower Y.over n) j x)
      (HodgeAtoms.projectiveCycleClass (schemePower Y.over n) j x) := by
  subst j
  rfl

/-- At cycle dimension `d`, the fixed-class descendant correlator is the descendant pairing
with the psi-capped virtual class. -/
theorem descendantCorrelator_eq_pairing
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (d : ℕ) (h : descendantCycleDim Y n b β = Int.ofNat d) :
    (descendantCorrelators Y n b).1 β γ =
      descendantPairing Y n β d γ (descendantPsiCapClass Y n β b (d : ℤ)) := by
  classical
  have hYnProps := schemePower_projective_integral Y n
  letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := hYnProps.1
  letI : IsLocallyNoetherian (schemePower Y.over n).left := hYnProps.2.1
  letI : IsProjective (schemePower Y.over n).hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
    hYnProps.2.2.2.1
  haveI : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  have hD : ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) +
        (tangentFirstChernClass Y.over
          (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β +
        (n : ℤ) - 3 - ∑ i, (b i : ℤ) = (d : ℤ) := by
    simpa only [descendantCycleDim, Int.ofNat_eq_natCast] using h
  have hHeq := HodgeAtoms.evaluationCycleClass_descendantEvaluationCycle Y n β b d hD
  have htrans := projectiveCycleClass_cast_heq Y n d
    (descendantCycleDim Y n b β) (descendantEvaluationCycle Y n β b) h
  have hcastEq : descendantCycleClass Y n b β d h =
      (show AlgebraicTopology.Singular.Homology ℚ
        (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d) from by
          simpa only [h] using HodgeAtoms.projectiveCycleClass (schemePower Y.over n)
            (descendantCycleDim Y n b β) (descendantEvaluationCycle Y n β b)) := by
    unfold descendantCycleClass
    rfl
  have hcycle : descendantCycleClass Y n b β d h =
      Stack.evaluationCycleClass Y n β d (descendantPsiCapClass Y n β b (d : ℤ)) := by
    apply eq_of_heq
    rw [hcastEq]
    unfold descendantCycleDim at htrans
    exact htrans.trans hHeq
  rw [descendantCorrelators_one_apply_ofNat Y n b β γ d h]
  unfold descendantPairing
  dsimp only
  have hcomp : (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) (2 * d) =
      DirectSum.component ℚ ℕ
        (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * d)
        (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) := rfl
  rw [hcomp, hcycle]

/-- The cycle dimension of the `i`-th lowered exponent equals that after inserting the unit
at the new first marking, when `b i ≠ 0`. -/
theorem descendantCycleDim_update_eq_cons
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (i : Fin n) (hi : b i ≠ 0) :
    descendantCycleDim Y n (Function.update b i (b i - 1)) β =
      descendantCycleDim Y (n + 1) (Fin.cons 0 b) β := by
  have hpos : 1 ≤ b i := Nat.one_le_iff_ne_zero.mpr hi
  have hcast : ((b i - 1 : ℕ) : ℤ) = (b i : ℤ) - 1 := by
    simpa using Nat.cast_sub (R := ℤ) hpos
  have hsum_update :
      (∑ j : Fin n, ((Function.update b i (b i - 1) j : ℕ) : ℤ)) =
        (∑ j : Fin n, (b j : ℤ)) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin n => ((Function.update b i (b i - 1) j : ℕ) : ℤ))
      (Finset.mem_univ i)]
    rw [Function.update_self, hcast]
    have hS : (∑ j ∈ Finset.univ.erase i,
          ((Function.update b i (b i - 1) j : ℕ) : ℤ)) =
        ∑ j ∈ Finset.univ.erase i, (b j : ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [Function.update_of_ne hji]
    rw [hS]
    have hEi := Finset.add_sum_erase Finset.univ
      (fun j : Fin n => (b j : ℤ)) (Finset.mem_univ i)
    rw [← hEi]
    omega
  have hsum_cons :
      (∑ j : Fin (n + 1), (((Fin.cons 0 b : Fin (n + 1) → ℕ) j) : ℤ)) =
        ∑ j : Fin n, (b j : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]
  simp only [descendantCycleDim]
  rw [hsum_update, hsum_cons]
  push_cast
  ring

end HodgeAtoms
