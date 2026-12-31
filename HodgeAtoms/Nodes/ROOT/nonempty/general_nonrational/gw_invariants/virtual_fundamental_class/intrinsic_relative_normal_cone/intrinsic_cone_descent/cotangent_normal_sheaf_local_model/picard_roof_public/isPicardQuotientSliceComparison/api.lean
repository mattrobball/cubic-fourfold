module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence

/-!
# Interface of the comparison of a restricted quotient with the quotient on a slice site
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- The comparison of a quotient on a slice site with the restriction of a quotient takes an object,
regarded again on the slice site, to its pushforward along the identification of the two maps of
sheaves. -/
theorem isPicardQuotientSliceComparison_fibre {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {V : C}
    [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type w)]
    [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type w)]
    {d : Arrow (Sheaf J AddCommGrpCat.{w})} {d' : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})}
    {e : d' ≅ (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d}
    {comparison : abelianQuotientStack (J.over V) d'.left d'.right d'.hom ⟶
      (Over.forget V).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)}
    (h : isPicardQuotientSliceComparison J V d d' e comparison) (W : Over V)
    (y : sliceQuotientObjects (J.over V) d'.left d'.right d'.hom W) :
    Nonempty ((fwdFunctor J d.left d.right d.hom V W).obj
        ((comparison.app ⟨op W⟩).toFunctor.obj y) ≅
      (QuotientObject.slicePushforward e.hom.left e.hom.right e.hom.w.symm W).obj y) := by
  obtain ⟨i⟩ := h
  have hs : (selectedPushforwardStackCoherence J V d'.hom ((J.overPullback AddCommGrpCat.{w} V).map
        d.hom) e.hom.left e.hom.right e.hom.w.symm).app ⟨op W⟩ =
      (QuotientObject.slicePushforward e.hom.left e.hom.right e.hom.w.symm W).toCatHom :=
    ((@Classical.choose _ _ (QuotientObject.exists_joint_monoidal_assignment
      (J := J.over V))) d'.hom ((J.overPullback AddCommGrpCat.{w} V).map d.hom)).trans_app
        e.hom.left e.hom.right e.hom.w.symm W
  have j := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i ⟨op W⟩)).app y
  have hr := congrArg (fun F : _ ⥤ _ => F.obj ((comparison.app ⟨op W⟩).toFunctor.obj y))
    (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom V W)
  exact ⟨eqToIso hr.symm ≪≫ j ≪≫ eqToIso (congrArg (fun t => t.toFunctor.obj y) hs)⟩

end HodgeAtoms.Stack
