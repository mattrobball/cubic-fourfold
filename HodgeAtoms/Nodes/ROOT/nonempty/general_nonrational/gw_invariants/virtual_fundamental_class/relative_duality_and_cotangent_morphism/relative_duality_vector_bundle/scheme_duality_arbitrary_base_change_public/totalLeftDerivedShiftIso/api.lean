module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Characterization of `totalLeftDerivedShiftIso` on the image of the localization functor `L`. -/
theorem totalLeftDerivedShiftIso_hom_app_L
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (F : C ⥤ H) (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [F.HasLeftDerivedFunctor W]
    {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A] [HasShift H A]
    [W.IsCompatibleWithShift A] [F.CommShift A] [L.CommShift A] (a : A) (X : C) :
    (totalLeftDerivedShiftIso F L W a).hom.app (L.obj X) ≫
        (shiftFunctor H a).map ((F.totalLeftDerivedCounit L W).app X) =
      (F.totalLeftDerived L W).map ((L.commShiftIso a).inv.app X) ≫
        (F.totalLeftDerivedCounit L W).app ((shiftFunctor C a).obj X) ≫
        (F.commShiftIso a).hom.app X := by
  let LF := F.totalLeftDerived L W
  let α := F.totalLeftDerivedCounit L W
  let pre : L ⋙ shiftFunctor D a ⋙ LF ⟶ shiftFunctor C a ⋙ F :=
    (Functor.associator L (shiftFunctor D a) LF).inv ≫
      Functor.whiskerRight (L.commShiftIso a).inv LF ≫
      (Functor.associator (shiftFunctor C a) L LF).hom ≫
      Functor.whiskerLeft (shiftFunctor C a) α
  let post : L ⋙ (LF ⋙ shiftFunctor H a) ⟶ F ⋙ shiftFunctor H a :=
    (Functor.associator L LF (shiftFunctor H a)).inv ≫
      Functor.whiskerRight α (shiftFunctor H a)
  haveI : (shiftFunctor D a ⋙ LF).IsLeftDerivedFunctor pre W := by
    rw [← (W.shiftLocalizerMorphism a).isLeftDerivedFunctor_iff_precomp
      L L (shiftFunctor D a) (L.commShiftIso a) pre α (Iso.refl _) (Iso.refl _)]
    infer_instance
  haveI : (LF ⋙ shiftFunctor H a).IsLeftDerivedFunctor post W := inferInstance
  have hfac := Functor.leftDerivedNatTrans_app (shiftFunctor D a ⋙ LF) (LF ⋙ shiftFunctor H a)
    pre post W (F.commShiftIso a).hom X
  simpa [totalLeftDerivedShiftIso, pre, post, LF, α, Category.assoc] using hfac

end HodgeAtoms
