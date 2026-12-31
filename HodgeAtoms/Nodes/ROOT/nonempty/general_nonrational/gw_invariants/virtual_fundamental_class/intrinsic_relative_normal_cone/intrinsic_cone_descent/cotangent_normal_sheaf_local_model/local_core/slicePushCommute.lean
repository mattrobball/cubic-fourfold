module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_compat

public noncomputable section
open CategoryTheory Opposite Limits Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Whiskered pushforward along the inverse of an isomorphism of arrows commutes
with slice restriction, up to the selected slice pushforward. -/
theorem whisker_additiveQuotientPushforward_sliceRestriction_iso
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C} (q : C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    {A B A' B' : Sheaf J AddCommGrpCat.{1}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (ι : Arrow.mk d ≅ Arrow.mk d') :
    Nonempty ((Over.forget q).op.toPseudofunctor.whiskerLeft
        (additiveQuotientPushforward J ι.inv).toStrongTrans ≫
      abelianQuotientStackSliceRestriction J A B d q ≅
    abelianQuotientStackSliceRestriction J A' B' d' q ≫
      selectedPushforwardStackCoherence J q
        ((J.overPullback AddCommGrpCat.{1} q).mapArrow.obj (Arrow.mk d')).hom
        ((J.overPullback AddCommGrpCat.{1} q).mapArrow.obj (Arrow.mk d)).hom
        ((J.overPullback AddCommGrpCat.{1} q).mapArrow.mapIso ι).inv.left
        ((J.overPullback AddCommGrpCat.{1} q).mapArrow.mapIso ι).inv.right
        ((J.overPullback AddCommGrpCat.{1} q).mapArrow.mapIso ι).inv.w.symm) := by
  let S := (J.overPullback AddCommGrpCat.{1} q).mapArrow
  obtain ⟨η, hη, compat, -⟩ := quotientPicard_slicePushforwardCompat.{1,1,1} J q
  obtain ⟨ε, hε, -⟩ := compat ι.inv _ _ (additiveQuotientPushforward_spec J ι.inv)
    (additiveQuotientPushforward_spec (J.over q) (S.map ι.inv))
  have h : Nonempty ((Over.forget q).op.toPseudofunctor.whiskerLeft
      (additiveQuotientPushforward J ι.inv).toStrongTrans ≫ (η (Arrow.mk d)).toStrongTrans ≅
      (η (Arrow.mk d')).toStrongTrans ≫
      (additiveQuotientPushforward (J.over q) (S.map ι.inv)).toStrongTrans) :=
    ⟨Pseudofunctor.StrongTrans.isoMk (fun c => @asIso _ _ _ _ (ε.app c) (hε c))
      (fun f => ε.naturality f)⟩
  rw [hη, hη, ← selectedPushforwardStackCoherence_arrow J q (S.map ι.inv)] at h
  exact h

end HodgeAtoms.Stack.CotangentLocal
