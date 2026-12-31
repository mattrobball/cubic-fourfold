module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_swap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Bicategory
open AlgebraicTopology AlgebraicTopology.Singular
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped TensorProduct DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The psi-capped evaluation pushforward class of the psi-capped virtual class, at a natural
degree. This is the degree-`k` term appearing inside `descendantEvaluationCycle`; it is written
with an explicit `(k : ℤ)`-degree so that proper-pushforward compatibility lemmas apply. -/
noncomputable def psiEvaluationPushforward
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) (k : ℕ) :
    letI := (schemePower_projective_integral Y n).2.1
    TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup
      (schemePower Y.over n).left (k : ℤ)) := by
  classical
  let Yn := schemePower Y.over n
  have hYnProps := schemePower_projective_integral Y n
  letI : AlgebraicGeometry.IsIntegral Yn.left := hYnProps.1
  letI : IsLocallyNoetherian Yn.left := hYnProps.2.1
  letI : IsProjective Yn.hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
  letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
  letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
  obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ := Stack.stableMapDMRealization_properties.{0} Y n β
  have hM : IsDeligneMumford (Stack.stableMapDMRealization Y n β).X ∧
      Stack.dmFiniteTypeProperStacks.IsSeparatedStack (Stack.stableMapDMRealization Y n β) ∧
      Stack.dmFiniteTypeProperStacks.IsFiniteTypeStack (Stack.stableMapDMRealization Y n β) :=
    ⟨hMdm, hMsep, hMft⟩
  let YnStack : Stack.StackOver (Spec (.of ℂ)) :=
    ⟨Stack.schemeStack Yn.left, schemeStackMap Yn.hom⟩
  have hYn : IsDeligneMumford YnStack.X ∧
      Stack.dmFiniteTypeProperStacks.IsSeparatedStack YnStack ∧
      Stack.dmFiniteTypeProperStacks.IsFiniteTypeStack YnStack :=
    Stack.schemeStackOver_dm_ft Yn
  have hEvProper := Stack.properDMStack_hom_isProper hM hYn hMprop
    (evaluationProductMorphism Y n β)
  exact LinearMap.lTensor ℚ (Stack.chowGroupSchemeStackHom ℂ Yn.left (k : ℤ)).toIntLinearMap
    (Stack.chowProperPushforward ℂ (k : ℤ) hM hYn (evaluationProductMorphism Y n β) hEvProper
      (descendantPsiCapClass Y n β b (k : ℤ)))

/-- Pushforward of the psi-capped virtual class along evaluation, then along the coordinate
permutation of `Yⁿ`, is the plain psi-capped evaluation pushforward of the permuted powers,
provided the relabelling isomorphism identifies the two psi-capped classes. -/
theorem homologyMap_projectiveCycleClass_psiEvaluationPushforward_swap
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) (b : Fin n → ℕ) :
    letI := Stack.degreeStableMapProperty_isClosed Y n β
    letI : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).1
    letI : IsLocallyNoetherian (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).2.1
    letI : IsProjective (schemePower Y.over n).hom :=
      (schemePower_projective_integral Y n).2.2.1
    letI : LocallyOfFiniteType (schemePower Y.over n).hom :=
      (schemePower_projective_integral Y n).2.2.2.1
    letI : (schemePower Y.over n).left.Over (Spec (.of ℂ)) :=
      ⟨(schemePower Y.over n).hom⟩
    letI : LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral Y n).2.2.2.1
    ∀ (hReindexClosed : ∀ (S : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
        (η : (Stack.markedMapSlicePseudofunctor Y.structureMap n).obj S),
        (Stack.degreeStableMapProperty Y n β).prop S η →
          (Stack.degreeStableMapProperty Y n β).prop S
            ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
      (rSlice : (Stack.degreeStableMapProperty Y n β).fullsubcategory ⟶
        (Stack.degreeStableMapProperty Y n β).fullsubcategory)
      (hApp : ∀ (S : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ),
        (rSlice.app S).toFunctor =
          Stack.markedMapReindexSliceApp Y.structureMap n (Stack.degreeStableMapProperty Y n β)
            σ hReindexClosed S)
      (r : Stack.StackOver.Hom (Stack.stableMapDMRealization Y n β)
        (Stack.stableMapDMRealization Y n β))
      (hCoh : Stack.IsCoherentSliceComparison
        (Stack.degreeForgetfulMorphism_realization Y n β)
        (Stack.degreeForgetfulMorphism_realization Y n β) rSlice r.left)
      (hM : Stack.IsSeparatedDMFiniteType (Stack.stableMapDMRealization Y n β))
      (hrProper : Stack.IsProperMorphismDMStacks hM hM r)
      (hpc : ∀ k : ℤ, Stack.chowProperPushforward ℂ k hM hM r hrProper
        (descendantPsiCapClass Y n β (b ∘ σ) k) = descendantPsiCapClass Y n β b k)
      (k : ℕ),
      homologyMap ℚ (2 * k)
          (complexAnalytification.map (schemePowerPerm Y.over n σ))
        (projectiveCycleClass (schemePower Y.over n) (k : ℤ)
          (psiEvaluationPushforward Y n β (b ∘ σ) k)) =
        projectiveCycleClass (schemePower Y.over n) (k : ℤ)
          (psiEvaluationPushforward Y n β b k) := by
  letI := Stack.degreeStableMapProperty_isClosed Y n β
  intro hReindexClosed rSlice hApp r hCoh hM hrProper hpc k
  classical
  let Yn := schemePower Y.over n
  let P : Stack.StackOver (Spec (.of ℂ)) := ⟨Stack.schemeStack Yn.left, schemeStackMap Yn.hom⟩
  have props := schemePower_projective_integral Y n
  letI : AlgebraicGeometry.IsIntegral Yn.left := props.1
  letI : IsLocallyNoetherian Yn.left := props.2.1
  letI : IsProjective Yn.hom := props.2.2.1
  letI : LocallyOfFiniteType Yn.hom := props.2.2.2.1
  letI : IsSeparated Yn.hom := props.2.2.2.2.1
  letI : QuasiCompact Yn.hom := props.2.2.2.2.2
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  obtain ⟨perm, perm_eq, hComm⟩ :=
    Stack.markingRelabel_evaluationProduct Y n β σ hReindexClosed rSlice hApp r hCoh
  have hP : Stack.IsSeparatedDMFiniteType P := Stack.schemeStackOver_dm_ft Yn
  have hMProper := (Stack.stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
  have evProper := Stack.properDMStack_hom_isProper hM hP hMProper (evaluationProductMorphism Y n β)
  have permProper := Stack.properDMStack_hom_isProper hP hP
    (Stack.schemeStackOver_isProper Yn) perm
  let p := schemePowerPerm Y.over n σ
  letI : IsProper (p.left ≫ Yn.hom) := by
    rw [Over.w p]
    infer_instance
  letI : IsProper p.left := IsProper.of_comp p.left Yn.hom
  letI : p.left.IsOver (Spec (.of ℂ)) := ⟨Over.w p⟩
  let M := Stack.stableMapDMRealization Y n β
  let ev := evaluationProductMorphism Y n β
  have hcongr : ∀ (g h : Stack.StackOver.Hom M P) (_ : g = h)
      (hg : Stack.IsProperMorphismDMStacks hM hP g) (hh : Stack.IsProperMorphismDMStacks hM hP h),
      Stack.chowProperPushforward ℂ (k : ℤ) hM hP g hg =
        Stack.chowProperPushforward ℂ (k : ℤ) hM hP h hh := by
    intro g h hgh hg hh
    subst hgh
    rfl
  have hPush : Stack.chowProperPushforward ℂ (k : ℤ) hP hP perm permProper
      (Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev evProper
        (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ))) =
      Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev evProper
        (descendantPsiCapClass Y n β b (k : ℤ)) := by
    have h₁ := congrArg (fun m => m (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ)))
      (Stack.chowProperPushforward_comp ℂ (k : ℤ) hM hP hP ev perm evProper permProper).2
    have h₂ := congrArg (fun m => m (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ)))
      (Stack.chowProperPushforward_comp ℂ (k : ℤ) hM hM hP r ev hrProper evProper).2
    have h₃ := congrArg (fun m => m (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ)))
      (hcongr _ _ hComm (Stack.dmStackProperComposition hM hM hP r ev hrProper evProper)
        (Stack.dmStackProperComposition hM hP hP ev perm evProper permProper))
    calc Stack.chowProperPushforward ℂ (k : ℤ) hP hP perm permProper
          (Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev evProper
            (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ)))
        = _ := h₁.symm
      _ = _ := h₃.symm
      _ = Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev evProper
            (Stack.chowProperPushforward ℂ (k : ℤ) hM hM r hrProper
              (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ))) := h₂
      _ = _ := congrArg _ (hpc (k : ℤ))
  have hChow : ((Stack.exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (k : ℤ)).choose).toAddMonoidHom =
      Stack.chowGroupSchemeStackHom ℂ Yn.left (k : ℤ) :=
    Stack.chowGroupSchemeStackHom_eq_of_compat ℂ _ _ _
      ((Stack.exists_addEquiv_chowGroup_schemeStack ℂ Yn.left (k : ℤ)).choose_spec)
  unfold psiEvaluationPushforward
  have hAgreement := Stack.schemeStack_chowProperPushforward ℂ Yn Yn p (k : ℤ)
    hP hP perm perm_eq permProper
    (Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev evProper
      (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ)))
  rw [hPush] at hAgreement
  rw [hChow] at hAgreement
  have key : TensorProduct.map LinearMap.id
        (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap
        (LinearMap.lTensor ℚ (Stack.chowGroupSchemeStackHom ℂ Yn.left (k : ℤ)).toIntLinearMap
          (Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev evProper
            (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ)))) =
      LinearMap.lTensor ℚ (Stack.chowGroupSchemeStackHom ℂ Yn.left (k : ℤ)).toIntLinearMap
        (Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev evProper
          (descendantPsiCapClass Y n β b (k : ℤ))) := hAgreement.symm
  refine (projectiveCycleClass_proper_pushforward Yn Yn p k
    (LinearMap.lTensor ℚ (Stack.chowGroupSchemeStackHom ℂ Yn.left (k : ℤ)).toIntLinearMap
      (Stack.chowProperPushforward ℂ (k : ℤ) hM hP ev evProper
        (descendantPsiCapClass Y n β (b ∘ σ) (k : ℤ))))).symm.trans ?_
  rw [key]

end HodgeAtoms
