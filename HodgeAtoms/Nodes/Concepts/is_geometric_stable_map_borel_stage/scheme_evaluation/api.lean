module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_chow_pushforward_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

set_option backward.isDefEq.respectTransparency false in
theorem projectiveCycleClass_stackEvaluation_of_equivalence
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap] [IsLocallyNoetherian Y.over.left]
    [LocallyOfFiniteType (Y.over.left ↘ S)]
    (P : Over S) [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left]
    [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S)]
    (δ : Y.over ⟶ P) [IsProper δ.left] (M : StackOver S) (hM : SeparatedDM(M)) :
    let A : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let B : StackOver S := ⟨schemeStack P.left, schemeStackMap P.hom⟩
    ∀ (hB : SeparatedDM(B)) (ev : StackOver.Hom M B) (hev : IsProperMorphismDMStacks hM hB ev)
      (c : StackOver.Hom A M) (_ : c.left.IsFiberwiseEquiv)
      (q : StackOver.Hom A B) (_ : q.left = schemeStackMap δ.left)
      (_ : Nonempty (((show A.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from c.left) ≫
        (show M.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor from ev.left)) ≅
        (show A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor from q.left))),
      projectiveCycleClass P (d : ℤ)
        (LinearMap.lTensor ℚ
          (exists_addEquiv_chowGroup_schemeStack ℂ P.left (d : ℤ)).choose.toAddMonoidHom.toIntLinearMap
          (chowProperPushforward ℂ (d : ℤ) hM hB ev hev
            (closedSubstackFundamentalChowClass M hM (top_isClosedSubstack M.X).choose (d : ℤ)))) =
        homologyMap ℚ (2 * d) (complexAnalytification.map δ) (rationalFundamentalClass d Y.over) := by
  intro A B hB ev hev c hc q hq e
  have hA : SeparatedDM(A) := schemeStackOver_dm_ft Y.over
  have hp : dmFiniteTypeProperStacks.IsProperStack A := by
    have hstr : IsProperHom (yoneda.map Y.structureMap) :=
      (scheme_agreement Y.structureMap).2.2.2.2.2.2.2.2.mpr (inferInstance : IsProper Y.structureMap)
    exact (algebraic_space_agreement_proper
      (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map Y.structureMap))
      (inferInstance : CompactSpace S) (inferInstance : QuasiSeparatedSpace S)).mpr hstr
  have hcp := properDMStack_hom_isProper hA hM hp c
  have hqp := properDMStack_hom_isProper hA hB hp q
  let a := closedSubstackFundamentalChowClass A hA (top_isClosedSubstack A.X).choose (d : ℤ)
  have hfund := closedSubstackFundamentalChow_pushforward_iso hA hM c hcp hc (d : ℤ)
  have hcomp := chowProperPushforward_comp_eq_of_iso hA hM hB c ev q hcp hev hqp e (d : ℤ)
  have hpush := (DFunLike.congr_fun hcomp a).trans
    (congrArg (chowProperPushforward ℂ (d : ℤ) hM hB ev hev) hfund)
  rw [← hpush]
  have hs := schemeStack_chowProperPushforward ℂ Y.over P δ (d : ℤ) hA hB q hq hqp a
  refine (congrArg (projectiveCycleClass P (d : ℤ)) hs).trans ?_
  let b := LinearMap.lTensor ℚ
    (exists_addEquiv_chowGroup_schemeStack ℂ Y.over.left (d : ℤ)).choose.toAddMonoidHom.toIntLinearMap a
  exact (projectiveCycleClass_proper_pushforward Y.over P δ d b).trans
    (congrArg (homologyMap ℚ (2 * d) (complexAnalytification.map δ))
      (pointEvalFundamentalClass_eq_rationalFundamentalClass Y d))

end HodgeAtoms
