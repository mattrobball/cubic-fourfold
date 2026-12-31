module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

@[blueprint "def.stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.yoneda_unit_pullback_component"]
theorem yonedaUnitPullbackComponent_eq
    {C : Type u} [Category.{v} C]
    {G_st : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, v + 1}} {T : C}
    (t : (CategoryTheory.Pseudofunctor.ofPresheaf.{v + 1} (yoneda.obj T)).StrongTrans G_st)
    (a₀ : G_st.obj ⟨op T⟩)
    (hmka : a₀ = (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{v + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    (W : C) (w' : W ⟶ T) :
    (eqToIso (congrArg ((G_st.map w'.op.toLoc).toFunctor.obj) hmka) ≪≫
      eqToIso (show (G_st.map w'.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{v + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        (Pseudofunctor.yonedaPullbackApp G_st T
          ((t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{v + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩).toFunctor.obj
          (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) by
            have hobj : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W)
                (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) = w' := rfl
            rw [← hobj]
            exact (Pseudofunctor.yonedaPullbackApp_toFunctor_obj G_st T
              ((t.app ⟨op T⟩).toFunctor.obj
                (show ULift.{v + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩
              (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩)).symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp G_st T
        t ⟨op W⟩)).symm.app
        (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩)) =
    (eqToIso (congrArg ((G_st.map w'.op.toLoc).toFunctor.obj) hmka) ≪≫
      (Cat.Hom.toNatIso (t.naturality w'.op.toLoc)).symm.app
        (show ULift.{v + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≪≫
      (t.app ⟨op W⟩).toFunctor.mapIso
        (eqToIso (show (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w' ≫ 𝟙 T⟩⟩) =
          ⟨⟨w'⟩⟩ by simp))) := by
  have key :
      (Cat.Hom.toNatIso (Pseudofunctor.yonedaUnitApp G_st T t ⟨op W⟩)).symm.app
        (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) =
      (Cat.Hom.toNatIso (t.naturality w'.op.toLoc)).symm.app
        (show ULift.{v + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≪≫
      (t.app ⟨op W⟩).toFunctor.mapIso
        (eqToIso (show (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w' ≫ 𝟙 T⟩⟩) =
          ⟨⟨w'⟩⟩ by simp)) := by
    apply Iso.ext
    show (Pseudofunctor.yonedaUnitApp G_st T t ⟨op W⟩).inv.toNatTrans.app
      (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) = _
    have h1 := Pseudofunctor.yonedaUnitApp_inv_toNatTrans_app G_st T t ⟨op W⟩ ⟨⟨w'⟩⟩
    rw [h1]
    rfl
  -- The second eqToIso's equation holds by definition.
  have hB2 : (G_st.map w'.op.toLoc).toFunctor.obj
      ((t.app ⟨op T⟩).toFunctor.obj
        (show ULift.{v + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
    (Pseudofunctor.yonedaPullbackApp G_st T
      ((t.app ⟨op T⟩).toFunctor.obj
        (show ULift.{v + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ⟨op W⟩).toFunctor.obj
      (show ULift.{v + 1} (Discrete (W ⟶ T)) from ⟨⟨w'⟩⟩) := rfl
  have hBmorph : eqToHom hB2 = 𝟙 _ := rfl
  apply Iso.ext
  rw [key]
  simp only [Iso.trans_hom, eqToIso.hom]
  erw [Iso.trans_hom]
  erw [eqToIso.hom]
  erw [hBmorph]
  erw [Category.id_comp]
  rfl

end HodgeAtoms.Stack
