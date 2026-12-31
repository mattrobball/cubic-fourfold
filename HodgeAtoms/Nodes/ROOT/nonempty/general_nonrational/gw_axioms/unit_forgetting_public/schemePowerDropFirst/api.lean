module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Data.Sigma.Interval
import Mathlib.Topology.List
import Mathlib.Topology.Order.WithTop
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

open scoped TensorProduct DirectSum

universe u

namespace HodgeAtoms






end HodgeAtoms

namespace HodgeAtoms.Stack




/-- Stabilizing and evaluating gives the same joint evaluation as dropping the first
coordinate after evaluating all markings. -/
theorem firstMarkingStabilization_evaluationProduct
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    let g := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    let p := schemePowerDropFirst Y.over n
    let P : StackOver (Spec (.of ℂ)) :=
      ⟨schemeStack (schemePower Y.over n).left, schemeStackMap (schemePower Y.over n).hom⟩
    let P' : StackOver (Spec (.of ℂ)) :=
      ⟨schemeStack (schemePower Y.over (n + 1)).left, schemeStackMap (schemePower Y.over (n + 1)).hom⟩
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
    let ev' : StackOver.Hom M' P' := evaluationProductMorphism Y (n + 1) β
    ∃ drop : StackOver.Hom P' P, drop.left = schemeStackMap p.left ∧
      (show M'.toOver ⟶ P.toOver from g ≫ ev) = (show M'.toOver ⟶ P.toOver from ev' ≫ drop) := by
  intro g p P P' M M' ev ev'
  let drop : StackOver.Hom P' P := Over.homMk (schemeStackMap p.left) (by
    change (schemeStackMap p.left).vcomp (schemeStackMap (schemePower Y.over n).hom) =
      schemeStackMap (schemePower Y.over (n + 1)).hom
    rw [← schemeStackMap_comp_eq, Over.w p])
  refine ⟨drop, rfl, ?_⟩
  apply Over.OverMorphism.ext
  apply strongTrans_eq_of_pt
  intro R x
  let _ := degreeStableMapProperty_isClosed Y (n + 1) β
  let F := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
  change (totalProj F).Fiber R at x
  rcases x with ⟨⟨T, η⟩, hT⟩
  change T.left = R at hT
  subst R
  rcases T with ⟨L, ⟨⟨⟩⟩, s⟩
  let η' := (((actualStabilizationStableRange Y n β hStable).2.val.1).app
    ⟨op (Over.mk s)⟩).toFunctor.obj η
  have qIso := (firstMarkingStabilization_sliceAppIso Y n β hStable L s).some.app η
  have hEv := hom_eq (yoneda.obj (schemePower Y.over n).left)
    ((ev.left.app ⟨op L⟩).toFunctor.map qIso.hom)
  have hLift :
      (schemePowerLift Y.over n
        (fun i => degreeEvaluationOver Y n β (Over.mk s) i η')).left =
      (schemePowerLift Y.over (n + 1)
        (fun i => degreeEvaluationOver Y (n + 1) β (Over.mk s) i η)).left ≫ p.left := by
    have hComp :
        schemePowerLift Y.over (n + 1)
            (fun i => degreeEvaluationOver Y (n + 1) β (Over.mk s) i η) ≫ p =
          schemePowerLift Y.over n
            (fun i => degreeEvaluationOver Y n β (Over.mk s) i η') := by
      dsimp only [p, schemePowerDropFirst]
      rw [schemePowerLift_comp]
      congr 1
      funext i
      rw [← firstMarkingStabilization_evaluationOver Y n β hStable (Over.mk s) η i]
      apply Over.OverMorphism.ext
      exact WidePullback.lift_π (fun _ : Fin (n + 1) => Y.over.hom) _ _ _ i.succ
    exact (congrArg CommaMorphism.left hComp).symm
  have comparison :=
    hEv.trans ((evaluationProductMorphism_onFamily Y n β L s η').trans hLift)
  exact comparison.trans (congrArg (· ≫ p.left)
    (evaluationProductMorphism_onFamily Y (n + 1) β L s η).symm)

/-- Vanishing of the projected evaluation cycle forces the primary correlator
with a unit first insertion to vanish. -/
theorem primaryCorrelator_unit_of_projectedChowZero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let M' := stableMapDMRealization Y (n + 1) β
    let Yn := schemePower Y.over n
    let Yn1 := schemePower Y.over (n + 1)
    let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let P' : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn1.left, schemeStackMap Yn1.hom⟩
    let ev' : StackOver.Hom M' P' := evaluationProductMorphism Y (n + 1) β
    ∀ (hM' : IsSeparatedDMFiniteType M') (hP : IsSeparatedDMFiniteType P)
      (hP' : IsSeparatedDMFiniteType P') (evProper : IsProperMorphismDMStacks hM' hP' ev')
      (drop : StackOver.Hom P' P) (_ : drop.left = schemeStackMap (schemePowerDropFirst Y.over n).left)
      (dropProper : IsProperMorphismDMStacks hP' hP drop),
      (∀ k : ℤ,
        chowProperPushforward ℂ k hM' hP (show M'.toOver ⟶ P.toOver from ev' ≫ drop)
          (dmStackProperComposition hM' hP' hP ev' drop evProper dropProper)
          (virtualFundamentalClass Y (n + 1) β k) = 0) →
      ∀ γ : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
        primaryCorrelator Y (n + 1) β (Fin.cases 1 γ) = 0 := by
  intro M' Yn Yn1 P P' ev' hM' hP hP' evProper drop drop_eq dropProper hZero γ
  have props := schemePower_projective_integral Y n
  have props' := schemePower_projective_integral Y (n + 1)
  let _ : AlgebraicGeometry.IsIntegral Yn.left := props.1
  let _ : IsLocallyNoetherian Yn.left := props.2.1
  let _ : IsProjective Yn.hom := props.2.2.1
  let _ : LocallyOfFiniteType Yn.hom := props.2.2.2.1
  let _ : AlgebraicGeometry.IsIntegral Yn1.left := props'.1
  let _ : IsLocallyNoetherian Yn1.left := props'.2.1
  let _ : IsProjective Yn1.hom := props'.2.2.1
  let _ : LocallyOfFiniteType Yn1.hom := props'.2.2.2.1
  let _ : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  let _ : Yn1.left.Over (Spec (.of ℂ)) := ⟨Yn1.hom⟩
  let _ : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  let _ : LocallyOfFiniteType (Yn1.left ↘ Spec (.of ℂ)) := props'.2.2.2.1
  let p := schemePowerDropFirst Y.over n
  let _ : IsSeparated Yn.hom := props.2.2.2.2.1
  let _ : IsProper (p.left ≫ Yn.hom) := by
    rw [Over.w p]
    infer_instance
  let _ : IsProper p.left := IsProper.of_comp p.left Yn.hom
  let _ : p.left.IsOver (Spec (.of ℂ)) := ⟨Over.w p⟩
  let L := TopCat.of (ComplexPoint Yn1)
  let R := TopCat.of (ComplexPoint Yn)
  let pTop : L ⟶ R := complexAnalytification.map p
  let pushed (k : ℤ) :=
    chowProperPushforward ℂ k hM' hP' ev' evProper (virtualFundamentalClass Y (n + 1) β k)
  let evCycle (k : ℤ) :=
    LinearMap.lTensor ℚ
      (exists_addEquiv_chowGroup_schemeStack ℂ Yn1.left k).choose.toAddMonoidHom.toIntLinearMap
      (pushed k)
  have hProjected (d : ℕ) :
      homologyMap ℚ (2 * d) pTop (projectiveCycleClass Yn1 (d : ℤ) (evCycle (d : ℤ))) = 0 := by
    have hAgreement := schemeStack_chowProperPushforward ℂ Yn1 Yn p (d : ℤ)
      hP' hP drop drop_eq dropProper (pushed (d : ℤ))
    have hComp := congrArg (fun m => m (virtualFundamentalClass Y (n + 1) β (d : ℤ)))
      (chowProperPushforward_comp ℂ (d : ℤ) hM' hP' hP ev' drop evProper dropProper).2
    have hz := hComp.symm.trans (hZero (d : ℤ))
    change chowProperPushforward ℂ (d : ℤ) hP' hP drop dropProper (pushed (d : ℤ)) = 0 at hz
    refine (projectiveCycleClass_proper_pushforward Yn1 Yn p d (evCycle (d : ℤ))).symm.trans ?_
    have hScheme := hAgreement.symm.trans (by rw [hz, map_zero])
    exact (congrArg (projectiveCycleClass Yn (d : ℤ)) hScheme).trans (map_zero _)
  let proj (i : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)
  let proj' (i : Fin (n + 1)) : schemePower Y.over (n + 1) ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) i)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) i)
  let f : Fin n → (R ⟶ TopCat.of (ComplexPoint Y.over)) := fun i =>
    complexAnalytification.map (proj i)
  let f' : Fin (n + 1) → (L ⟶ TopCat.of (ComplexPoint Y.over)) := fun i =>
    complexAnalytification.map (proj' i)
  have hComposed : (fun i : Fin n => f' i.succ) = fun i => pTop ≫ f i := by
    funext i
    dsimp only [f', pTop, f]
    have hp : p ≫ proj i = proj' i.succ := by
      apply Over.OverMorphism.ext
      exact WidePullback.lift_π (fun _ : Fin n => Y.over.hom) _ _ _ i
    exact (congrArg complexAnalytification.map hp.symm).trans
      (complexAnalytification.map_comp p (proj i))
  have hOne : (ordinaryCohomologyPullback ℂ (f' 0).hom).toLinearMap 1 = 1 :=
    map_one (ordinaryCohomologyPullback ℂ (f' 0).hom)
  have hProduct : externalCupProduct ℂ (n + 1) f' (Fin.cases 1 γ) =
      ordinaryCohomologyPullback ℂ pTop.hom (externalCupProduct ℂ n f γ) := by
    have hHead : externalCupProduct ℂ (n + 1) f' (Fin.cases 1 γ) =
        externalCupProduct ℂ n (fun i => f' i.succ) γ := by
      simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.prod_cons,
        Fin.cases_zero, Fin.cases_succ, hOne, one_mul]
    rw [hHead, hComposed]
    exact externalCupProduct_precomp ℂ pTop n f γ
  unfold primaryCorrelator
  dsimp only
  split
  · rfl
  · rename_i d hd
    change mixedKroneckerPairing ℂ L (2 * d)
      ((externalCupProduct ℂ (n + 1) f' (Fin.cases 1 γ)) (2 * d))
      (projectiveCycleClass Yn1 (d : ℤ) (evCycle (d : ℤ))) = 0
    rw [hProduct]
    have hDegree :
        (ordinaryCohomologyPullback ℂ pTop.hom (externalCupProduct ℂ n f γ)) (2 * d) =
          TopCat.singularCohomologyMap pTop (2 * d) ((externalCupProduct ℂ n f γ) (2 * d)) := by
      change ((ordinaryCohomologyPullback ℂ pTop.hom).toLinearMap
        (externalCupProduct ℂ n f γ)) (2 * d) = _
      rw [ordinaryCohomologyPullback_toLinearMap]
      rfl
    rw [hDegree, mixedKroneckerPairing_naturality, hProjected d, map_zero]


end HodgeAtoms.Stack
