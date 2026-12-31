module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.stack_top_is_closed_substack
import TauCeti.AlgebraicTopology.Singular.Reduced
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_fundamental_class

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

/-- Under the diagonal pushforward formula, the rational evaluation cycle class on a target
isomorphic to a point is the class of a point with coefficient one. -/
@[blueprint "point_eval_diagonal_normalization"]
theorem pointEvalCycle_augmentation_of_diagonal_formula
    (Y : SmoothProjectiveComplexVariety) (hIso : IsIso Y.structureMap)
    (hdiag :
      let S := Spec (CommRingCat.of ℂ)
      let YStack : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
      let M₃ := stableMapDMRealization Y 3 0
      let Yn₃ := schemePower Y.over 3
      let Yn₃Stack : StackOver S := ⟨schemeStack Yn₃.left, schemeStackMap Yn₃.hom⟩
      let ev₃ : StackOver.Hom M₃ Yn₃Stack := evaluationProductMorphism Y 3 0
      let diagonal := schemePowerLift Y.over 3 (fun _ => 𝟙 Y.over)
      let diagonalStack : StackOver.Hom YStack Yn₃Stack :=
        StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
          change _ ≫ diagonal.left ≫ Yn₃.hom = _ ≫ Y.over.hom
          rw [Over.w diagonal])
      let hM₃data := stableMapDMRealization_properties.{0} Y 3 0
      let hM₃ : SeparatedDM(M₃) :=
        ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
      let hYn₃Props := schemePower_projective_integral Y 3
      letI : LocallyOfFiniteType Yn₃.hom := hYn₃Props.2.2.2.1
      letI : IsSeparated Yn₃.hom := hYn₃Props.2.2.2.2.1
      letI : QuasiCompact Yn₃.hom := hYn₃Props.2.2.2.2.2
      let hYn₃ : SeparatedDM(Yn₃Stack) := schemeStackOver_dm_ft Yn₃
      let hY : SeparatedDM(YStack) := schemeStackOver_dm_ft Y.over
      let hev₃ := properDMStack_hom_isProper hM₃ hYn₃ hM₃data.2.2.2.2.2 ev₃
      let wholeY := (top_isClosedSubstack YStack.X).choose
      ∃ hδ : IsProperMorphismDMStacks hY hYn₃ diagonalStack,
        ∀ (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap],
          chowProperPushforward ℂ d hM₃ hYn₃ ev₃ hev₃
              (virtualFundamentalClass Y 3 0 d) =
            chowProperPushforward ℂ d hY hYn₃ diagonalStack hδ
        (closedSubstackFundamentalChowClass YStack hY wholeY d)) :
    ∃ x : ComplexPoint (schemePower Y.over 3),
      evaluationCycleClass Y 3 0 0 (virtualFundamentalClass Y 3 0 0) =
        (TauCeti.singularHomology₀Section (C := ModuleCat ℚ)
          (ModuleCat.of ℚ ℚ) x).hom 1 := by
  classical
  have : IsIso Y.structureMap := hIso
  have hSmooth0 : SmoothOfRelativeDimension 0 Y.structureMap := by
    rw [← AlgebraicGeometry.Etale.iff_smoothOfRelativeDimension_zero]
    infer_instance
  let : SmoothOfRelativeDimension 0 Y.structureMap := hSmooth0
  obtain ⟨hδ, hpush⟩ := hdiag
  let diagonal : Y.over ⟶ schemePower Y.over 3 :=
    schemePowerLift Y.over 3 (fun _ => 𝟙 Y.over)
  let YStack : StackOver (Spec (CommRingCat.of ℂ)) :=
    ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
  let Yn₃ := schemePower Y.over 3
  let Yn₃Stack : StackOver (Spec (CommRingCat.of ℂ)) :=
    ⟨schemeStack Yn₃.left, schemeStackMap Yn₃.hom⟩
  let ev₃ : StackOver.Hom (stableMapDMRealization Y 3 0) Yn₃Stack :=
    evaluationProductMorphism Y 3 0
  let diagonalStack : StackOver.Hom YStack Yn₃Stack :=
    StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
      change _ ≫ diagonal.left ≫ Yn₃.hom = _ ≫ Y.over.hom
      rw [Over.w diagonal])
  let hM₃data := stableMapDMRealization_properties.{0} Y 3 0
  let hM₃ : SeparatedDM(stableMapDMRealization Y 3 0) :=
    ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
  let hYn₃Props := schemePower_projective_integral Y 3
  let : LocallyOfFiniteType Yn₃.hom := hYn₃Props.2.2.2.1
  let : IsSeparated Yn₃.hom := hYn₃Props.2.2.2.2.1
  let : QuasiCompact Yn₃.hom := hYn₃Props.2.2.2.2.2
  let hYn₃ : SeparatedDM(Yn₃Stack) := schemeStackOver_dm_ft Yn₃
  let hY : SeparatedDM(YStack) := schemeStackOver_dm_ft Y.over
  let hev₃ := properDMStack_hom_isProper hM₃ hYn₃ hM₃data.2.2.2.2.2 ev₃
  let wholeY := (top_isClosedSubstack YStack.X).choose
  let : Y.over.left.Over (Spec (.of ℂ)) := ⟨Y.over.hom⟩
  have : LocallyOfFiniteType (Y.over.left ↘ Spec (.of ℂ)) :=
    (inferInstance : LocallyOfFiniteType Y.over.hom)
  have : IsLocallyNoetherian Y.over.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.over.hom
  have : AlgebraicGeometry.IsIntegral Yn₃.left := hYn₃Props.1
  have : IsLocallyNoetherian Yn₃.left := hYn₃Props.2.1
  have : IsProjective Yn₃.hom := hYn₃Props.2.2.1
  have : IsSeparated Yn₃.hom := hYn₃Props.2.2.2.2.1
  have : QuasiCompact Yn₃.hom := hYn₃Props.2.2.2.2.2
  let : Yn₃.left.Over (Spec (.of ℂ)) := ⟨Yn₃.hom⟩
  have : LocallyOfFiniteType (Yn₃.left ↘ Spec (.of ℂ)) := hYn₃Props.2.2.2.1
  have hIsProper : IsProper (diagonal.left ≫ Yn₃.hom) := by
    rw [Over.w diagonal]
    change IsProper Y.structureMap
    infer_instance
  have : IsProper diagonal.left := IsProper.of_comp diagonal.left Yn₃.hom
  have heval : evaluationCycleClass Y 3 0 0 (virtualFundamentalClass Y 3 0 0) =
      projectiveCycleClass Yn₃ (0 : ℤ)
        (LinearMap.lTensor ℚ
          (chowGroupSchemeStackHom ℂ Yn₃.left (0 : ℤ)).toIntLinearMap
          (chowProperPushforward ℂ (0 : ℤ) hM₃ hYn₃ ev₃ hev₃
            (virtualFundamentalClass Y 3 0 0))) := rfl
  have hpush0 : chowProperPushforward ℂ (0 : ℤ) hM₃ hYn₃ ev₃ hev₃
        (virtualFundamentalClass Y 3 0 0) =
      chowProperPushforward ℂ (0 : ℤ) hY hYn₃ diagonalStack hδ
        (closedSubstackFundamentalChowClass YStack hY wholeY (0 : ℤ)) := hpush 0
  have hcmpYn : (chowGroupSchemeStackHom ℂ Yn₃.left (0 : ℤ)).toIntLinearMap =
      (exists_addEquiv_chowGroup_schemeStack ℂ Yn₃.left (0 : ℤ)).choose.toAddMonoidHom.toIntLinearMap := by
    congr 1
    exact (chowGroupSchemeStackHom_eq_of_compat ℂ Yn₃.left (0 : ℤ) _
      (exists_addEquiv_chowGroup_schemeStack ℂ Yn₃.left (0 : ℤ)).choose_spec).symm
  have hstack := schemeStack_chowProperPushforward ℂ Y.over Yn₃ diagonal (0 : ℤ)
    hY hYn₃ diagonalStack rfl hδ
    (closedSubstackFundamentalChowClass YStack hY wholeY (0 : ℤ))
  have hcycle : projectiveCycleClass Yn₃ (0 : ℤ)
        (LinearMap.lTensor ℚ
          (chowGroupSchemeStackHom ℂ Yn₃.left (0 : ℤ)).toIntLinearMap
          (chowProperPushforward ℂ (0 : ℤ) hY hYn₃ diagonalStack hδ
            (closedSubstackFundamentalChowClass YStack hY wholeY (0 : ℤ)))) =
      homologyMap ℚ 0 (complexAnalytification.map diagonal)
        (projectiveCycleClass Y.over (0 : ℤ)
          (LinearMap.lTensor ℚ
            (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (0 : ℤ)).choose.toAddMonoidHom.toIntLinearMap
            (closedSubstackFundamentalChowClass YStack hY wholeY (0 : ℤ)))) := by
    rw [hcmpYn, hstack]
    exact projectiveCycleClass_proper_pushforward Y.over Yn₃ diagonal 0 _
  have hfund : projectiveCycleClass Y.over (0 : ℤ)
        (LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (0 : ℤ)).choose.toAddMonoidHom.toIntLinearMap
          (closedSubstackFundamentalChowClass YStack hY wholeY (0 : ℤ))) =
      rationalFundamentalClass 0 Y.over :=
    pointEvalFundamentalClass_eq_rationalFundamentalClass Y 0
  let X₀ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
  have : AlgebraicGeometry.IsIntegral X₀.left := inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of ℂ)))
  have : SmoothOfRelativeDimension 0 X₀.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (CommRingCat.of ℂ))))
  have : IsProjective X₀.hom :=
    complexSpecIdentity_isProjective
  let e : X₀ ≅ Y.over := Over.isoMk (asIso Y.structureMap).symm
  have hmapiso := rationalFundamentalClass_map_iso 0 X₀ Y.over e
  have hX0 : rationalFundamentalClass 0 X₀ =
      (TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) (𝟙 X₀)).hom 1 := by
    rw [rationalFundamentalClass_eq_analytic_orientation]
    exact complexSpec_rationalFundamentalClass
  have hnat : ∀ {A B : Over (Spec (CommRingCat.of ℂ))} (f : A ⟶ B)
      (z : ComplexPoint A) (r : ℚ),
      homologyMap ℚ 0 (complexAnalytification.map f)
          ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) z).hom r) =
        (TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ)
          ((complexAnalytification.map f) z)).hom r := by
    intro A B f z r
    have h := TauCeti.singularHomology₀Section_naturality (ModuleCat.of ℚ ℚ)
      (complexAnalytification.map f) z
    have helem := congrArg (fun g : ModuleCat.of ℚ ℚ ⟶
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of (ComplexPoint B)) => g.hom r) h
    exact helem
  refine ⟨(complexAnalytification.map diagonal)
    ((complexAnalytification.map e.hom) (𝟙 X₀)), ?_⟩
  have step1 : evaluationCycleClass Y 3 0 0 (virtualFundamentalClass Y 3 0 0) =
      homologyMap ℚ 0 (complexAnalytification.map diagonal)
        (rationalFundamentalClass 0 Y.over) := by
    rw [heval, hpush0, hcycle, hfund]
  have step2 : homologyMap ℚ 0 (complexAnalytification.map diagonal)
        (rationalFundamentalClass 0 Y.over) =
      homologyMap ℚ 0 (complexAnalytification.map diagonal)
        (homologyMap ℚ 0 (complexAnalytification.map e.hom)
          ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) (𝟙 X₀)).hom 1)) := by
    congr 1
    rw [← hmapiso, hX0]
    rfl
  have step3 : homologyMap ℚ 0 (complexAnalytification.map diagonal)
        (homologyMap ℚ 0 (complexAnalytification.map e.hom)
          ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) (𝟙 X₀)).hom 1)) =
      (TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ)
        ((complexAnalytification.map diagonal)
          ((complexAnalytification.map e.hom) (𝟙 X₀)))).hom 1 := by
    rw [hnat e.hom (𝟙 X₀) (1 : ℚ),
      hnat diagonal ((complexAnalytification.map e.hom) (𝟙 X₀)) (1 : ℚ)]
  exact step1.trans (step2.trans step3)

end HodgeAtoms
