module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedPushInverse

public section
open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal
universe w

set_option backward.isDefEq.respectTransparency false in
theorem isPicardQuotientSliceComparison_of_inverse {C : Type*} [Category* C]
    (J : GrothendieckTopology C) (V : C)
    [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type w)]
    [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    (d' : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
    (e : d' ≅ (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d)
    (comparison : abelianQuotientStack (J.over V) d'.left d'.right d'.hom ⟶
      (Over.forget V).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)) :
    let slice := abelianQuotientStackSliceRestriction J d.left d.right d.hom V
    let back := selectedPushforwardStackCoherence J V
      ((J.overPullback AddCommGrpCat.{w} V).map d.hom) d'.hom
      e.inv.left e.inv.right e.inv.w.symm
    (comparison ≫ slice ≫ back ≅ 𝟙 (abelianQuotientStack (J.over V) d'.left d'.right d'.hom)) →
    isPicardQuotientSliceComparison J V d d' e comparison := by
  intro slice back h
  let Q := abelianQuotientStack (J.over V) d'.left d'.right d'.hom
  let t := (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d
  let Q' := abelianQuotientStack (J.over V) t.left t.right t.hom
  let f : Q ⟶ Q' := selectedPushforwardStackCoherence J V d'.hom t.hom
    e.hom.left e.hom.right e.hom.w.symm
  have i : back ≫ f ≅ 𝟙 Q' := by
    have k := (additiveQuotientPushforward_comp_id_iso (J.over V) e).some
    rw [IsAdditiveQuotientPushforward.toStrongTrans_eq_selectedPushforwardStackCoherence
        J V (additiveQuotientPushforward_spec (J.over V) e.inv),
      IsAdditiveQuotientPushforward.toStrongTrans_eq_selectedPushforwardStackCoherence
        J V (additiveQuotientPushforward_spec (J.over V) e.hom)] at k
    exact k
  refine ⟨?_⟩
  exact (Bicategory.rightUnitor (comparison ≫ slice)).symm ≪≫
    (Bicategory.whiskerLeftIso _ i).symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso ((Bicategory.associator _ _ _) ≪≫ h) f ≪≫
    Bicategory.leftUnitor f

end HodgeAtoms.Stack.CotangentLocal
