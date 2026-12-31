module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.slice_restriction

/-!
# Classes under the comparison of a restricted quotient with the quotient on a slice site
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- The comparison of the quotient of a map `d'` on a slice site with the restriction of the
quotient of `d` acts on classes by the map of cokernels which the identification of `d'` with the
restriction of `d` induces, followed by the comparison of the cokernel of the restriction with the
restricted cokernel. -/
theorem isPicardQuotientSliceComparison_class {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {V : C} [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify (J.over V) AddCommGrpCat.{w}]
    [∀ W : Over V, HasWeakSheafify ((J.over V).over W) (Type w)]
    [∀ W : Over V, ((J.over V).over W).WEqualsLocallyBijective (Type w)]
    {d : Arrow (Sheaf J AddCommGrpCat.{w})} {d' : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})}
    {e : d' ≅ (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d}
    {comparison : abelianQuotientStack (J.over V) d'.left d'.right d'.hom ⟶
      (Over.forget V).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom)}
    (h : isPicardQuotientSliceComparison J V d d' e comparison) (W : Over V)
    (y : sliceQuotientObjects (J.over V) d'.left d'.right d'.hom W)
    (κ : cokernel ((J.overPullback AddCommGrpCat.{w} V).map d.hom) ⟶
      (J.overPullback AddCommGrpCat.{w} V).obj (cokernel d.hom))
    (hκ : cokernel.π ((J.overPullback AddCommGrpCat.{w} V).map d.hom) ≫ κ =
      (J.overPullback AddCommGrpCat.{w} V).map (cokernel.π d.hom)) :
    quotientObjectClass W.left (show sliceQuotientObjects J d.left d.right d.hom W.left from
        (comparison.app ⟨op W⟩).toFunctor.obj y) =
      κ.hom.app (op W) ((cokernel.map d'.hom ((J.overPullback AddCommGrpCat.{w} V).map d.hom)
        e.hom.left e.hom.right e.hom.w.symm.symm).hom.app (op W) (quotientObjectClass W y)) := by
  obtain ⟨i⟩ := isPicardQuotientSliceComparison_fibre h W y
  exact (quotientObjectClass_sliceRestriction V W _ κ hκ).symm.trans
    (congrArg (κ.hom.app (op W)) ((quotientObjectClass_eq_of_hom W i.hom).trans
      (quotientObjectClass_slicePushforward e.hom.left e.hom.right e.hom.w.symm W y)))

end HodgeAtoms.Stack
