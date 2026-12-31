module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.cover_restriction.atlas_square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.trivial_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.trivial_action_descent.naturality_slice
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "bMap" X:max => (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction
local notation "und(" f ")" => (coherentActionUnderlyingMap Tgrp _ _ _ _ f).left
local notation "Desc(" Y ", " act ", " K ")" =>
  EquivariantActionGroupoidDescent Sₖ (Grp.X Tgrp) (Y).isDM.1 act K
    (groupSchemeActionProduct_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford Tgrp (Y).toStackOver (Y).isDM.1)
    (smallEtaleHasDerivedCategory _)
theorem GoodPairTorsorFrame.frameMapIso {Y : AffineEquivariantDMStack k r}
    {F : FppfSliceStack Sₖ}
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    (b : Y.action.action ⟶ (trivialEquivariantDMStack F hF r).action.action)
    (hb : IsClosedImmersion und(b))
    {act : DmStackGroupAction (G := Grp.X Tgrp) Y.toStackOver.X Y.toStackOver.toBase}
    (hact : DmActionRealizesCoherentAction (X := Y.stack) act Y.action)
    {v d : ℤ} {a : EdidinGrahamStablePair (K := k) r v d} (𝔣 𝔣' : GoodPairTorsorFrame Y act a)
    : Nonempty (@Iso ((a.principalCover (qMap Y)).X.toSchPseudofunctor ⟶ Y.toStackOver.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory 𝔣.p 𝔣'.p) := by
  obtain ⟨cF⟩ := 𝔣.cartesian_atlas.twoCell
  obtain ⟨cF'⟩ := 𝔣'.cartesian_atlas.twoCell
  obtain ⟨cB⟩ := (stackActionQuotientAtlasMap_isTwoCartesian Tgrp Y.stack F Y.action
    (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) b).twoCell
  have cF2 : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((a.principalProjection (qMap Y)).left ≫ (a.toQuotient (qMap Y)).left)
      (𝔣.p ≫ (stackActionQuotientAtlasMap Tgrp Y.stack Y.action).left) := cF
  have cF'2 : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((a.principalProjection (qMap Y)).left ≫ (a.toQuotient (qMap Y)).left)
      (𝔣'.p ≫ (stackActionQuotientAtlasMap Tgrp Y.stack Y.action).left) := cF'
  have cB2 : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((stackActionQuotientAtlasMap Tgrp Y.stack Y.action).left ≫
        (stackActionQuotientMap Tgrp Y.stack F Y.action
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) b).left)
      (und(b) ≫ (stackActionQuotientAtlasMap Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left) := cB
  -- Both frame maps agree after `b` and then the atlas of `F`, by pasting the frame
  -- square with the atlas square for `b`.
  have e𝔣 :=
    Bicategory.associator (B := SchPseudofunctor.{0}) 𝔣.p und(b)
        (stackActionQuotientAtlasMap Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) 𝔣.p cB2.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) 𝔣.p
        (stackActionQuotientAtlasMap Tgrp Y.stack Y.action).left
        (stackActionQuotientMap Tgrp Y.stack F Y.action
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) b).left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cF2.symm
        (stackActionQuotientMap Tgrp Y.stack F Y.action
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) b).left
  have e𝔣' :=
    Bicategory.associator (B := SchPseudofunctor.{0}) 𝔣'.p und(b)
        (stackActionQuotientAtlasMap Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) 𝔣'.p cB2.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) 𝔣'.p
        (stackActionQuotientAtlasMap Tgrp Y.stack Y.action).left
        (stackActionQuotientMap Tgrp Y.stack F Y.action
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) b).left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cF'2.symm
        (stackActionQuotientMap Tgrp Y.stack F Y.action
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) b).left
  have ΔF := e𝔣 ≪≫ e𝔣'.symm
  -- The evaluation of the identity cocone for the trivial action, from the descent slice.
  obtain ⟨desc, hdesc⟩ : ∃ desc : (stackActionQuotientSlicePresentation Tgrp F
        ((trivialCoherentAction (yonedaGrp.obj Tgrp) F.val).restrictGroup
          (yonedaGrp.map (𝟙 Tgrp)))).1 ⟶ F.val,
      IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc := by
    refine ⟨torsorQuotientCoconeDescentMap (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _), ?_⟩
    have hheq : HEq (torsorQuotientCoconeDescentMap (𝟙 Tgrp) F F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _))
        (trivialActionDescentSlice Tgrp F) := by
      have step {B B' : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) F.val}
          (e : B = B') (m : (stackActionQuotientSlicePresentation Tgrp F B).1 ⟶ F.val)
          (m' : (stackActionQuotientSlicePresentation Tgrp F B').1 ⟶ F.val)
          (h : m' = (congrArg (fun C => (stackActionQuotientSlicePresentation Tgrp F C).1
            ⟶ F.val) e).mp m) : HEq m m' := by
        subst B'
        exact heq_of_eq h.symm
      exact step (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 Tgrp)) F.val)
        (torsorQuotientCoconeDescentMap (𝟙 Tgrp) F F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _))
        (trivialActionDescentSlice Tgrp F) (trivialActionDescentSlice_eq Tgrp F)
    exact (IsTorsorQuotientCoconeEvaluationId.iff_evaluation Tgrp hheq).mp
      (trivialActionDescentSlice_evaluation Tgrp F)
  obtain ⟨isoIF⟩ := atlas_trivialActionQuotientProjection_iso Tgrp F hdesc
  -- Whisker by the projection `[F/T] ⟶ F` and cancel the atlas section, giving
  -- agreement after `b` alone.
  have Δb : @Iso _ Pseudofunctor.StrongTrans.homCategory (𝔣.p ≫ und(b)) (𝔣'.p ≫ und(b)) :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝔣.p ≫ und(b))).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (𝔣.p ≫ und(b)) isoIF.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) (𝔣.p ≫ und(b))
        (stackActionQuotientAtlasMap Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left
        (trivialActionQuotientProjection Tgrp F desc hdesc).left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ΔF
        (trivialActionQuotientProjection Tgrp F desc hdesc).left ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) (𝔣'.p ≫ und(b))
        (stackActionQuotientAtlasMap Tgrp F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left
        (trivialActionQuotientProjection Tgrp F desc hdesc).left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (𝔣'.p ≫ und(b)) isoIF ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝔣'.p ≫ und(b))
  -- Cancel `b`, a closed immersion hence fibrewise fully faithful.
  obtain ⟨c', -⟩ := exists_whiskerRightIso_eq_of_fullyFaithful
    (fun z => (isClosedImmersion_fibrewise_fullyFaithful und(b) hb z.as.unop).2)
    (fun z => (isClosedImmersion_fibrewise_fullyFaithful und(b) hb z.as.unop).1) Δb
  exact ⟨c'⟩

end HodgeAtoms
