module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_chow_pushforward_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Topology.List
import Mathlib.Topology.Order.WithTop

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- The evaluation pushforward of the virtual class of `M_{0,3}(Y,0)` is the small-diagonal
pushforward of the fundamental class of `Y`. -/
@[blueprint "degree_zero_three_point_evaluation_cycle"]
theorem degreeZero_threePoint_evaluationCycle (Y : SmoothProjectiveComplexVariety) :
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
    let hM₃ : SeparatedDM(M₃) := ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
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
        chowProperPushforward ℂ d hM₃ hYn₃ ev₃ hev₃ (virtualFundamentalClass Y 3 0 d) =
          chowProperPushforward ℂ d hY hYn₃ diagonalStack hδ
            (closedSubstackFundamentalChowClass YStack hY wholeY d) := by
  -- Introduce the let-bound data of the statement
  intro S YStack M₃ Yn₃ Yn₃Stack ev₃ diagonal diagonalStack hM₃data hM₃ hYn₃Props hYn₃ hY hev₃ wholeY
  -- Diagonal is proper because it comes from a proper stack Y (projective)
  have hYproper : dmFiniteTypeProperStacks.IsProperStack YStack := by
    -- Y is projective over Spec ℂ, hence its scheme morphism is proper,
    -- hence the scheme stack is a proper DM stack via the algebraic-space agreement.
    have hStructProper : IsProper Y.structureMap :=
      IsProjective.isProper (f := Y.structureMap)
    have hStructHom : IsProperHom (yoneda.map Y.structureMap) :=
      (scheme_agreement Y.structureMap).2.2.2.2.2.2.2.2.mpr hStructProper
    -- The algebraic-space morphism and the scheme morphism have the same Yoneda map
    have hAlg : IsProperHom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map Y.structureMap).hom := hStructHom
    have := algebraic_space_agreement_proper (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map Y.structureMap))
      (by infer_instance : CompactSpace (Spec (CommRingCat.of ℂ)))
      (by infer_instance : QuasiSeparatedSpace (Spec (CommRingCat.of ℂ)))
    -- StackOver.ofAlgSpace of this Over is definitionally YStack
    have hEq : StackOver.ofAlgSpace (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map Y.structureMap)) = YStack := rfl
    rw [← hEq]
    exact this.mpr hAlg
  have hDiag : IsProperMorphismDMStacks hY hYn₃ diagonalStack :=
    properDMStack_hom_isProper hY hYn₃ hYproper diagonalStack
  refine ⟨hDiag, ?_⟩
  intro d hd
  have hvirt : ∀ k, virtualFundamentalClass Y 3 0 k =
      closedSubstackFundamentalChowClass M₃ hM₃ ((top_isClosedSubstack M₃.X).choose) k :=
    degreeZero_threePoint_virtualClass Y
  obtain ⟨constant, hIso, hCell, _⟩ := degreeZero_threePoint_constantFamily Y
  have hConstProper : IsProperMorphismDMStacks hY hM₃ constant :=
    properDMStack_hom_isProper hY hM₃ hYproper constant
  have hComp : IsProperMorphismDMStacks hY hYn₃ (show YStack.toOver ⟶ Yn₃Stack.toOver from constant ≫ ev₃) :=
    dmStackProperComposition hY hM₃ hYn₃ constant ev₃ hConstProper hev₃
  have hCompPush :
      chowProperPushforward ℂ (d : ℤ) hY hYn₃ (show YStack.toOver ⟶ Yn₃Stack.toOver from constant ≫ ev₃) hComp =
        (chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃).comp
          (chowProperPushforward ℂ (d : ℤ) hY hM₃ constant hConstProper) :=
    (chowProperPushforward_comp ℂ (d : ℤ) hY hM₃ hYn₃ constant ev₃ hConstProper hev₃).2
  have hIsoPush :
      chowProperPushforward ℂ (d : ℤ) hY hYn₃ (show YStack.toOver ⟶ Yn₃Stack.toOver from constant ≫ ev₃) hComp =
        chowProperPushforward ℂ (d : ℤ) hY hYn₃ diagonalStack hDiag := by
    have hiso' :
        Nonempty (((show YStack.X.toSchPseudofunctor ⟶ M₃.X.toSchPseudofunctor from constant.left) ≫
            (show M₃.X.toSchPseudofunctor ⟶ Yn₃Stack.X.toSchPseudofunctor from ev₃.left)) ≅
          (show YStack.X.toSchPseudofunctor ⟶ Yn₃Stack.X.toSchPseudofunctor from diagonalStack.left)) :=
      hCell
    have hChowIso :
        chowProperPushforward ℂ (d : ℤ) hY hYn₃ diagonalStack hDiag =
          (chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃).comp
            (chowProperPushforward ℂ (d : ℤ) hY hM₃ constant hConstProper) :=
      chowProperPushforward_comp_eq_of_iso hY hM₃ hYn₃ constant ev₃ diagonalStack hConstProper hev₃ hDiag hiso' (d : ℤ)
    calc chowProperPushforward ℂ (d : ℤ) hY hYn₃ (show YStack.toOver ⟶ Yn₃Stack.toOver from constant ≫ ev₃) hComp
        = (chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃).comp
            (chowProperPushforward ℂ (d : ℤ) hY hM₃ constant hConstProper) := hCompPush
      _ = chowProperPushforward ℂ (d : ℤ) hY hYn₃ diagonalStack hDiag := hChowIso.symm
  have hFundTrans :
      chowProperPushforward ℂ (d : ℤ) hY hM₃ constant hConstProper
          (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ)) =
        closedSubstackFundamentalChowClass M₃ hM₃ ((top_isClosedSubstack M₃.X).choose) (d : ℤ) :=
    closedSubstackFundamentalChow_pushforward_iso hY hM₃ constant hConstProper hIso (d : ℤ)
  have e1 :
      chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃ (virtualFundamentalClass Y 3 0 (d : ℤ)) =
        chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃
          (closedSubstackFundamentalChowClass M₃ hM₃ ((top_isClosedSubstack M₃.X).choose) (d : ℤ)) := by
    rw [hvirt (d : ℤ)]
  have e2 :
      chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃
          (closedSubstackFundamentalChowClass M₃ hM₃ ((top_isClosedSubstack M₃.X).choose) (d : ℤ)) =
        chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃
          (chowProperPushforward ℂ (d : ℤ) hY hM₃ constant hConstProper
            (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ))) := by
    rw [← hFundTrans]
  have e3 :
      chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃
          (chowProperPushforward ℂ (d : ℤ) hY hM₃ constant hConstProper
            (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ))) =
        chowProperPushforward ℂ (d : ℤ) hY hYn₃ (show YStack.toOver ⟶ Yn₃Stack.toOver from constant ≫ ev₃) hComp
          (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ)) := by
    rw [hCompPush]
    simp [LinearMap.comp_apply]
  have e4 :
      chowProperPushforward ℂ (d : ℤ) hY hYn₃ (show YStack.toOver ⟶ Yn₃Stack.toOver from constant ≫ ev₃) hComp
          (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ)) =
        chowProperPushforward ℂ (d : ℤ) hY hYn₃ diagonalStack hDiag
          (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ)) := by
    rw [hIsoPush]
  calc chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃ (virtualFundamentalClass Y 3 0 (d : ℤ))
      = chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃
          (closedSubstackFundamentalChowClass M₃ hM₃ ((top_isClosedSubstack M₃.X).choose) (d : ℤ)) := e1
    _ = chowProperPushforward ℂ (d : ℤ) hM₃ hYn₃ ev₃ hev₃
          (chowProperPushforward ℂ (d : ℤ) hY hM₃ constant hConstProper
            (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ))) := e2
    _ = chowProperPushforward ℂ (d : ℤ) hY hYn₃ (show YStack.toOver ⟶ Yn₃Stack.toOver from constant ≫ ev₃) hComp
          (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ)) := e3
    _ = chowProperPushforward ℂ (d : ℤ) hY hYn₃ diagonalStack hDiag
          (closedSubstackFundamentalChowClass YStack hY wholeY (d : ℤ)) := e4

end HodgeAtoms
