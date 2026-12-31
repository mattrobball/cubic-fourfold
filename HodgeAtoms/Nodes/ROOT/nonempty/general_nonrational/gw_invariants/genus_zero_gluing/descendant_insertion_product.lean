module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_descendant_cycle_diagonal
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_divisor_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum BigOperators TensorProduct
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- In degree zero, for `n ≥ 1`, the fixed-class rational descendant correlator depends on the
insertion classes only through their ordered cup product. -/
theorem degreeZero_descendantCorrelators_insertion_product
    (Y : SmoothProjectiveComplexVariety) {n : ℕ} (hn : 1 ≤ n)
    (b : Fin n → ℕ)
    (al al' : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (hprod : (List.ofFn al).prod = (List.ofFn al').prod) :
    (descendantCorrelators Y n b).1 0 al = (descendantCorrelators Y n b).1 0 al' := by
  classical
  by_cases hneg : descendantCycleDim Y n b 0 < 0
  · rw [descendantCorrelators_one_apply_neg Y n b 0 al hneg,
      descendantCorrelators_one_apply_neg Y n b 0 al' hneg]
  · have hk0 : 0 ≤ descendantCycleDim Y n b 0 := not_lt.mp hneg
    obtain ⟨d, hd⟩ : ∃ d : ℕ, descendantCycleDim Y n b 0 = Int.ofNat d :=
      ⟨(descendantCycleDim Y n b 0).toNat, (Int.toNat_of_nonneg hk0).symm⟩
    let S := Spec (CommRingCat.of ℂ)
    let Yn := schemePower Y.over n
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let TYn : TopCat.{0} := TopCat.of (ComplexPoint Yn)
    let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let YnStack : StackOver S := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let hP := schemePower_projective_integral Y n
    letI : Yn.left.Over S := ⟨Yn.hom⟩
    letI : IsLocallyNoetherian Yn.left := hP.2.1
    letI : IsProjective Yn.hom := hP.2.2.1
    letI : LocallyOfFiniteType Yn.hom := hP.2.2.2.1
    letI : LocallyOfFiniteType (Yn.left ↘ S) := hP.2.2.2.1
    letI : IsSeparated Yn.hom := hP.2.2.2.2.1
    letI : QuasiCompact Yn.hom := hP.2.2.2.2.2
    letI : IsIntegral Yn.left := hP.1
    letI : Y.over.left.Over S := ⟨Y.over.hom⟩
    letI : LocallyOfFiniteType (Y.over.left ↘ S) :=
      inferInstanceAs (LocallyOfFiniteType Y.over.hom)
    letI : IsLocallyNoetherian Y.over.left :=
      LocallyOfFiniteType.isLocallyNoetherian Y.over.hom
    let diag := schemePowerLift Y.over n (fun _ => 𝟙 Y.over)
    let diagonalStack : StackOver.Hom YStack YnStack :=
      StackOver.Hom.mk' (schemeStackMap diag.left) (fun _ _ => by
        change _ ≫ diag.left ≫ Yn.hom = _ ≫ Y.over.hom
        rw [Over.w diag])
    have hYDM : IsDeligneMumford YStack.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack YStack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack YStack :=
      schemeStackOver_dm_ft Y.over
    have hYnDM : IsDeligneMumford YnStack.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack YnStack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack YnStack :=
      schemeStackOver_dm_ft Yn
    have hYproper : dmFiniteTypeProperStacks.IsProperStack YStack :=
      schemeStackOver_isProper Y.over
    have hDiag : IsProperMorphismDMStacks hYDM hYnDM diagonalStack :=
      properDMStack_hom_isProper hYDM hYnDM hYproper diagonalStack
    haveI : IsProper (diag.left ≫ Yn.hom) := by
      rw [Over.w diag]
      change IsProper Y.structureMap
      infer_instance
    haveI : IsProper diag.left := IsProper.of_comp diag.left Yn.hom
    let hdExp := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hdExp.choose Y.structureMap := hdExp.choose_spec
    letI : SmoothOfRelativeDimension hdExp.choose Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension hdExp.choose Y.structureMap)
    let E : ℤ := (hdExp.choose : ℤ) +
      (tangentFirstChernClass Y.over hdExp.choose).2.2 0 +
      (n : ℤ) - 3 - ∑ i, (b i : ℤ)
    have hD : E = (d : ℤ) := by
      have h := hd
      rw [descendantCycleDim_eq] at h
      simpa only [Int.ofNat_eq_natCast, hdExp] using h
    -- G2: the descendant evaluation cycle is a pushforward along the small diagonal.
    obtain ⟨z0, hz0⟩ := degreeZero_descendantCycle_diagonal Y n hn b
    let eChowY := (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left E).choose
    let W : TensorProduct ℤ ℚ (Chow.ChowGroup Y.over.left E) :=
      LinearMap.lTensor ℚ eChowY.toAddMonoidHom.toIntLinearMap z0
    have hAgree := HodgeAtoms.Stack.schemeStack_chowProperPushforward ℂ Y.over Yn diag E
      hYDM hYnDM diagonalStack rfl hDiag z0
    have hDesc : descendantEvaluationCycle Y n 0 b =
        LinearMap.lTensor ℚ
          (HodgeAtoms.Chow.ChowGroup.map ℂ diag.left).toIntLinearMap W := by
      have hL : LinearMap.lTensor ℚ
            (@HodgeAtoms.Stack.exists_addEquiv_chowGroup_schemeStack ℂ _ Yn.left
              ⟨Yn.hom⟩ hP.2.2.2.1 hP.2.1 E).choose.toAddMonoidHom.toIntLinearMap
            (chowProperPushforward ℂ E hYDM hYnDM diagonalStack hDiag z0) =
          descendantEvaluationCycle Y n 0 b := hz0
      -- Both sides agree by the scheme-stack Chow comparison for proper pushforward.
      exact hL.symm.trans hAgree
    -- The evaluation cycle class is a homology pushforward along the small diagonal.
    let w : TensorProduct ℤ ℚ (Chow.ChowGroup Y.over.left (d : ℤ)) :=
      Eq.mp (congrArg (fun t : ℤ => TensorProduct ℤ ℚ (Chow.ChowGroup Y.over.left t)) hD) W
    have hCastKey : ∀ (e : ℤ) (he : e = (d : ℤ))
        (v : TensorProduct ℤ ℚ (Chow.ChowGroup Y.over.left e)),
        HEq (projectiveCycleClass Yn e
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.map ℂ diag.left).toIntLinearMap v))
            (projectiveCycleClass Yn (d : ℤ)
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.map ℂ diag.left).toIntLinearMap
                (Eq.mp (congrArg (fun t : ℤ =>
                  TensorProduct ℤ ℚ (Chow.ChowGroup Y.over.left t)) he) v))) := by
      intro e he v
      subst e
      rfl
    have hProj : projectiveCycleClass Yn (d : ℤ)
          (LinearMap.lTensor ℚ
            (HodgeAtoms.Chow.ChowGroup.map ℂ diag.left).toIntLinearMap w) =
        AlgebraicTopology.Singular.homologyMap ℚ (2 * d)
          (complexAnalytification.map diag)
          (projectiveCycleClass Y.over (d : ℤ) w) := by
      have h := projectiveCycleClass_proper_pushforward Y.over Yn diag d w
      simpa only [LinearMap.lTensor_def] using h
    have hEval : Stack.evaluationCycleClass Y n 0 d
          (descendantPsiCapClass Y n 0 b (d : ℤ)) =
        AlgebraicTopology.Singular.homologyMap ℚ (2 * d)
          (complexAnalytification.map diag)
          (projectiveCycleClass Y.over (d : ℤ) w) := by
      have h1 := evaluationCycleClass_descendantEvaluationCycle Y n 0 b d hD
      rw [hDesc] at h1
      have h2 := hCastKey E hD W
      have h3 : HEq (Stack.evaluationCycleClass Y n 0 d
            (descendantPsiCapClass Y n 0 b (d : ℤ)))
          (projectiveCycleClass Yn (d : ℤ)
            (LinearMap.lTensor ℚ
              (HodgeAtoms.Chow.ChowGroup.map ℂ diag.left).toIntLinearMap w)) :=
        h1.symm.trans h2
      exact (eq_of_heq h3).trans hProj
    let diagTop : TY ⟶ TYn := complexAnalytification.map diag
    have hId : ∀ (X : TopCat.{0}) (x : OrdinaryCohomologyRing X ℚ),
        ordinaryCohomologyPullback ℚ (𝟙 X : X ⟶ X).hom x = x := by
      intro X x
      have h : (ordinaryCohomologyPullback ℚ (𝟙 X : X ⟶ X).hom).toLinearMap =
          LinearMap.id := by
        refine DirectSum.linearMap_ext _ fun r => LinearMap.ext fun a => ?_
        refine (Stack.ordinaryCohomologyPullback_lof ℚ (𝟙 X) r a).trans ?_
        exact congrArg
          (DirectSum.lof ℚ ℕ
            (fun s => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) s)) r)
          (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id X r) a)
      exact LinearMap.congr_fun h x
    have hdiag_proj : ∀ i : Fin n,
        diagTop ≫ Stack.schemePowerProjTop Y.over n i = 𝟙 TY := by
      intro i
      have hleft : diag.left ≫
          WidePullback.π (fun _ : Fin n => Y.over.hom) i = 𝟙 Y.scheme := by
        change WidePullback.lift Y.over.hom (fun _ : Fin n => 𝟙 Y.scheme) _ ≫
          WidePullback.π (fun _ : Fin n => Y.over.hom) i = 𝟙 Y.scheme
        rw [WidePullback.lift_π]
      let projOver : Yn ⟶ Y.over :=
        Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)
      have hproj : diag ≫ projOver = 𝟙 Y.over := by
        apply Over.OverMorphism.ext
        exact hleft
      have hcomp : diagTop ≫ Stack.schemePowerProjTop Y.over n i =
          complexAnalytification.map (diag ≫ projOver) :=
        (complexAnalytification.map_comp diag projOver).symm
      rw [hcomp, hproj, complexAnalytification.map_id]
      rfl
    have hPair : ∀ γ : Fin n → ⨁ r : ℕ,
        ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r),
        (descendantCorrelators Y n b).1 0 γ =
          mixedKroneckerPairing ℚ TY (2 * d)
            (DirectSum.component ℚ ℕ
              (fun r => ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
                (ModuleCat.of ℚ ℚ) r)) (2 * d)
              ((List.ofFn γ).prod))
            (projectiveCycleClass Y.over (d : ℤ) w) := by
      intro γ
      rw [descendantCorrelator_eq_pairing Y n b 0 γ d hd]
      rw [descendantPairing_eq]
      rw [hEval]
      have hpull : TopCat.singularCohomologyMap diagTop (2 * d)
          ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) (2 * d)) =
          DirectSum.component ℚ ℕ
            (fun r => ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
              (ModuleCat.of ℚ ℚ) r)) (2 * d)
            ((List.ofFn γ).prod) := by
        rw [← Stack.ordinaryCohomologyPullback_apply ℚ diagTop
          (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) (2 * d)]
        have hpullProd : ordinaryCohomologyPullback ℚ diagTop.hom
            (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) =
            (List.ofFn γ).prod := by
          rw [← externalCupProduct_precomp ℚ diagTop n
            (Stack.schemePowerProjTop Y.over n) γ]
          have hfun : (fun i : Fin n =>
              diagTop ≫ Stack.schemePowerProjTop Y.over n i) =
              fun _ : Fin n => (𝟙 TY : TY ⟶ TY) := funext hdiag_proj
          rw [hfun, externalCupProduct_eq_def]
          simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
          have hlist : List.ofFn (fun i : Fin n =>
              (ordinaryCohomologyPullback ℚ (𝟙 TY : TY ⟶ TY).hom).toLinearMap (γ i)) =
              List.ofFn γ := by
            apply congrArg List.ofFn
            funext i
            exact hId TY (γ i)
          rw [hlist]
        exact congrArg (fun z => DirectSum.component ℚ ℕ
          (fun r => ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) r)) (2 * d) z) hpullProd
      change mixedKroneckerPairing ℚ TYn (2 * d)
          ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) (2 * d))
          (AlgebraicTopology.Singular.homologyMap ℚ (2 * d) diagTop
            (projectiveCycleClass Y.over (d : ℤ) w)) = _
      have hnat := mixedKroneckerPairing_naturality (K := ℚ) diagTop (2 * d)
        ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) (2 * d))
        (projectiveCycleClass Y.over (d : ℤ) w)
      rw [← hnat]
      rw [hpull]
    rw [hPair al, hPair al', hprod]

end HodgeAtoms

