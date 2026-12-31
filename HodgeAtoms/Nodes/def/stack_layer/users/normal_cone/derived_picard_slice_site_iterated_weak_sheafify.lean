module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Equivalence

@[expose] public section

universe w v u

open CategoryTheory

namespace HodgeAtoms.Stack
@[blueprint "derived_picard_slice_site_iterated_weak_sheafify"]
theorem derivedPicard_sliceSite_iteratedWeakSheafify {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {A : Type*} [Category A]
    [∀ U : C, HasWeakSheafify (J.over U) A] :
    ∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) A := by
  intro U V
  haveI : HasWeakSheafify (J.over V.left) A := ‹∀ U : C, HasWeakSheafify (J.over U) A› V.left
  haveI : (Over.iteratedSliceEquiv V).inverse.IsDenseSubsite (J.over V.left)
      ((J.over U).over V) := inferInstance
  have transportIso :
      ((Equivalence.sheafCongr ((J.over U).over V) (J.over V.left)
          (Over.iteratedSliceEquiv V) A).functor ⋙ sheafToPresheaf (J.over V.left) A ⋙
        (Over.iteratedSliceEquiv V).op.congrLeft.inverse) ≅
      sheafToPresheaf ((J.over U).over V) A :=
    NatIso.ofComponents (fun F ↦ Functor.isoWhiskerRight
      (Over.iteratedSliceEquiv V).op.unitIso.symm F.obj) (by
      set_option backward.defeqAttrib.useBackward true in
      set_option backward.isDefEq.respectTransparency.types false in
      aesop_cat)
  refine ⟨(Over.iteratedSliceEquiv V).op.congrLeft.functor ⋙
    presheafToSheaf (J.over V.left) A ⋙
      (Equivalence.sheafCongr ((J.over U).over V) (J.over V.left)
        (Over.iteratedSliceEquiv V) A).inverse,
    ⟨(((Over.iteratedSliceEquiv V).op.congrLeft.toAdjunction.comp
        (sheafificationAdjunction (J.over V.left) A)).comp
      (Equivalence.sheafCongr ((J.over U).over V) (J.over V.left)
        (Over.iteratedSliceEquiv V) A).symm.toAdjunction).ofNatIsoRight
      transportIso⟩⟩
end HodgeAtoms.Stack
