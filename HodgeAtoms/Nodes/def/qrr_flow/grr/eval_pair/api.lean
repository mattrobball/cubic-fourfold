module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.eval_pair
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_index
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.eval_pair
import HodgeAtoms.Nodes.«def».qrr_flow.grr.drop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
variable (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (γ : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℤ)

include hStable in
/-- Evaluation after forgetting equals evaluation against a leading unit. -/
theorem qrrFlowGRREvalPush :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let g := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    let hM := stableMapDMRealization_dm Y n β
    let hM' := stableMapDMRealization_dm Y (n+1) β
    ∀ (hg : IsProperMorphismDMStacks hM' hM g),
    let T : CH[M'] →ₗ[ℚ] CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hM' hM g hg)
    ∀ x, qrrFlowEvaluationPairing Y n β γ k (T x) =
      qrrFlowEvaluationPairing Y (n+1) β (Fin.cases 1 γ) k x := by
  intro M M' g hM hM' hg T x
  let Yn := schemePower Y.over n
  let Yn1 := schemePower Y.over (n + 1)
  let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  let P' : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn1.left, schemeStackMap Yn1.hom⟩
  let ev : StackOver.Hom M P := evaluationProductMorphism Y n β
  let ev' : StackOver.Hom M' P' := evaluationProductMorphism Y (n + 1) β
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
  let c := DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) k
  let c' := DirectSum.component ℚ ℤ (fun d => rationalChowGroup M'.X d) k
  have hc : c.comp T = (chowProperPushforward ℂ k hM' hM g hg).comp c' := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro z
    dsimp only [c, c', T, LinearMap.comp_apply]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    by_cases e : k = m
    · subst m
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    simp only [DirectSum.component.of, dite_eq_right (Ne.symm e), map_zero]
  have hcomm : chowProperPushforward ℂ k hM hP ev evProper (c (T x)) =
      chowProperPushforward ℂ k hP' hP drop dropProper
        (chowProperPushforward ℂ k hM' hP' ev' ev'Proper (c' x)) := by
    rw [show c (T x) = _ from LinearMap.congr_fun hc x, LinearMap.comp_apply]
    have e := congrArg (fun m => m (c' x))
      (chowProperPushforward_comp ℂ k hM' hM hP g ev hg evProper).2
    refine e.symm.trans ?_
    refine Eq.trans ?_ (congrArg (fun m => m (c' x))
      (chowProperPushforward_comp ℂ k hM' hP' hP ev' drop ev'Proper dropProper).2)
    exact Eq.mp (congrArg (fun p =>
      ∀ hp : IsProperMorphismDMStacks hM' hP p,
        chowProperPushforward ℂ k hM' hP (show M'.toOver ⟶ P.toOver from g ≫ ev)
          (dmStackProperComposition hM' hM hP g ev hg evProper) (c' x) =
        chowProperPushforward ℂ k hM' hP p hp (c' x)) factor) (fun _ => rfl) _
  let : AlgebraicGeometry.IsIntegral Yn.left := props.1
  let : IsProjective Yn.hom := props.2.2.1
  let : IsLocallyNoetherian Yn.left := props.2.1
  let : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  refine Eq.trans (congrArg (fun z => totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Yn))
    (externalCupProduct ℂ n (schemePowerProjTop Y.over n) γ)
    (projectiveCycleClassTotal Yn k
      (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn.left k).toIntLinearMap z))) hcomm) ?_
  exact qrrFlowGRRDrop Y n γ k hP hP' drop drop_eq dropProper _

/-- Projecting an extra marking through a coefficient of the twist. -/
theorem qrrFlowGRREvalTwist {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf Y.scheme) (r s : ℕ) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y (n + 1) β
    let g := (actualStabilizationStableRange Y n β hStable).2.val.2.1
    let hM := stableMapDMRealization_dm Y n β
    let hM' := stableMapDMRealization_dm Y (n+1) β
    ∀ (hg : IsProperMorphismDMStacks hM' hM g),
    let T : CH[M'] →ₗ[ℚ] CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hM' hM g hg)
    ∀ x, qrrFlowEvaluationPairing Y n β γ k
      (((qrrFlowTwistingOperationTotal n β W hW V s).coeff r).val (T x)) =
      qrrFlowEvaluationPairing Y (n+1) β (Fin.cases 1 γ) k
        (((qrrFlowTwistingOperationTotal (n+1) β W hW V s).coeff r).val x) := by
  intro M M' g hM hM' hg T x
  rw [← qrrFlowGRRForgetTwist hStable hW V hg r s x]
  exact qrrFlowGRREvalPush Y n β hStable γ k hg _


/-- Rational Chow image of a selected homogeneous component by joint evaluation. -/
def qrrFlowGRREvalImage (F : SmoothProjectiveComplexVariety) (m : ℕ)
    (δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (degree : ℤ) :
    letI : IsLocallyNoetherian (schemePower F.over m).left :=
      (schemePower_projective_integral F m).2.1
    CH[stableMapDMRealization F m δ] →ₗ[ℚ]
      TensorProduct ℤ ℚ (Chow.ChowGroup (schemePower F.over m).left degree) := by
  let M := stableMapDMRealization F m δ
  let Fn := schemePower F.over m
  have hFnProps := schemePower_projective_integral F m
  letI : IsLocallyNoetherian Fn.left := hFnProps.2.1
  letI : IsSeparated Fn.hom := hFnProps.2.2.2.2.1
  letI : LocallyOfFiniteType Fn.hom := hFnProps.2.2.2.1
  letI : QuasiCompact Fn.hom := hFnProps.2.2.2.2.2
  letI : Fn.left.Over (Spec (.of ℂ)) := ⟨Fn.hom⟩
  letI : LocallyOfFiniteType (Fn.left ↘ Spec (.of ℂ)) := hFnProps.2.2.2.1
  let FnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Fn.left, schemeStackMap Fn.hom⟩
  have hM := stableMapDMRealization_dm F m δ
  have hMprop := (stableMapDMRealization_properties.{0} F m δ).2.2.2.2.2
  have hFn : IsDeligneMumford FnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack FnStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack FnStack := schemeStackOver_dm_ft Fn
  let ev : StackOver.Hom M FnStack := evaluationProductMorphism F m δ
  have hEvProper : IsProperMorphismDMStacks hM hFn ev :=
    properDMStack_hom_isProper hM hFn hMprop ev
  letI : AlgebraicGeometry.IsIntegral Fn.left := hFnProps.1
  letI : IsProjective Fn.hom := hFnProps.2.2.1
  let c := DirectSum.component ℚ ℤ (fun d => rationalChowGroup M.X d) degree
  let evPush := chowProperPushforward ℂ degree hM hFn ev hEvProper
  let evCycle := LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Fn.left degree).toIntLinearMap
  exact
    { toFun := fun x => evCycle (evPush (c x))
      map_add' := by intros; simp only [map_add]
      map_smul' := by intros; simp only [map_rat_smul, RingHom.id_apply] }

/-- The external test of the image is evaluation pairing on the moduli stack. -/
theorem qrrFlowGRREvalImage_pair (F : SmoothProjectiveComplexVariety) (m : ℕ)
    (δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : ℤ) (x : CH[stableMapDMRealization F m δ])
    (a : Fin m → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over m).left :=
      (schemePower_projective_integral F m).1
    letI : IsLocallyNoetherian (schemePower F.over m).left :=
      (schemePower_projective_integral F m).2.1
    letI : IsProjective (schemePower F.over m).hom :=
      (schemePower_projective_integral F m).2.2.1
    letI : LocallyOfFiniteType ((schemePower F.over m).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F m).2.2.2.1
    totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over m)))
      (externalCupProduct ℂ m (schemePowerProjTop F.over m) a)
      (projectiveCycleClassTotal (schemePower F.over m) k (qrrFlowGRREvalImage F m δ k x)) =
    qrrFlowEvaluationPairing F m δ a k x := by
  rfl

end HodgeAtoms

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

theorem qrrFlowGRREvalImage_lof (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack (schemePower Y.over n)))
    (e : IsProperMorphismDMStacks hM hZ (evaluationProductMorphism Y n β))
    (k : ℤ) (ξ : rationalChowGroup (stableMapDMRealization Y n β).X k) :
    letI : IsLocallyNoetherian (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).2.1
    qrrFlowGRREvalImage Y n β k (DirectSum.lof ℚ ℤ _ k ξ) =
      LinearMap.lTensor ℚ (@exists_addEquiv_chowGroup_schemeStack ℂ _
        (schemePower Y.over n).left ⟨(schemePower Y.over n).hom⟩
        (schemePower_projective_integral Y n).2.2.2.1
        (schemePower_projective_integral Y n).2.1 k).choose.toAddMonoidHom.toIntLinearMap
        (chowProperPushforward ℂ _ hM hZ (evaluationProductMorphism Y n β) e ξ) := by
  let Z := schemePower Y.over n
  letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
  letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := (schemePower_projective_integral Y n).2.2.2.1
  letI : IsLocallyNoetherian Z.left := (schemePower_projective_integral Y n).2.1
  change LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left k).toIntLinearMap
    (chowProperPushforward ℂ k hM hZ (evaluationProductMorphism Y n β) e
      (DirectSum.component ℚ ℤ (fun d => rationalChowGroup (stableMapDMRealization Y n β).X d) k
        (DirectSum.lof ℚ ℤ _ k ξ))) = _
  rw [DirectSum.component.lof_self, chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom]
end HodgeAtoms
