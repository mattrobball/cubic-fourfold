module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.lifted_cell
import StacksFrontier.CategoryTheory.TwoFibreProduct.InducedFunctor

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- A lifted square whose comparison functor is an equivalence on each fibre
gives a Cartesian square before lifting the hom universes. -/
theorem isTwoCartesian_of_lifted_cell
    {A B C D : StackInGroupoids.{0}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (right : StackInGroupoids.Hom B D) (bottom : StackInGroupoids.Hom C D)
    (comm_lift : liftStrongTrans.{1} top ≫ liftStrongTrans.{1} right ≅
      liftStrongTrans.{1} left ≫ liftStrongTrans.{1} bottom)
    (h : ∀ b : Scheme.{0}ᵒᵖ,
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
      ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor
      ((A.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩)).obj
      { fst := ((liftStrongTrans.{1} top).app ⟨b⟩).toFunctor
        snd := ((liftStrongTrans.{1} left).app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm_lift ⟨b⟩) }).IsEquivalence) :
    IsTwoCartesian top left right bottom := by
  obtain ⟨comm, hcomm⟩ := liftStrongTrans_vcomp_descend top left right bottom comm_lift
  refine ⟨{
    isGroupoidValued_source := fun T => B.isGroupoid T
    isGroupoidValued_target := fun T => D.isGroupoid T
    isGroupoidValued_base := fun T => C.isGroupoid T
    apex := A.toSchPseudofunctor
    fst := top
    snd := left
    comm := comm
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let Φ : A.toSchPseudofunctor.obj ⟨b⟩ ⥤
      CategoricalPullback (right.app ⟨b⟩).toFunctor (bottom.app ⟨b⟩).toFunctor :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (right.app ⟨b⟩).toFunctor (bottom.app ⟨b⟩).toFunctor (A.toSchPseudofunctor.obj ⟨b⟩)).obj
      { fst := (top.app ⟨b⟩).toFunctor
        snd := (left.app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨b⟩) }
  let Φ_lift : (A.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩ ⥤
      CategoricalPullback ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
        ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
      ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor
      ((A.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩)).obj
      { fst := ((liftStrongTrans.{1} top).app ⟨b⟩).toFunctor
        snd := ((liftStrongTrans.{1} left).app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm_lift ⟨b⟩) }
  have hΦ : Φ_lift.IsEquivalence := h b
  let upA : A.toSchPseudofunctor.obj ⟨b⟩ ⥤ (A.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩ :=
    ULiftHom.equiv.functor
  let upB : B.toSchPseudofunctor.obj ⟨b⟩ ⥤ (B.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩ :=
    ULiftHom.equiv.functor
  let upC : C.toSchPseudofunctor.obj ⟨b⟩ ⥤ (C.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩ :=
    ULiftHom.equiv.functor
  let upD : D.toSchPseudofunctor.obj ⟨b⟩ ⥤ (D.toSchPseudofunctor.comp catULift.{1}).obj ⟨b⟩ :=
    ULiftHom.equiv.functor
  have : upA.IsEquivalence := ULiftHom.equiv.isEquivalence_functor
  have : upB.IsEquivalence := ULiftHom.equiv.isEquivalence_functor
  have : upC.IsEquivalence := ULiftHom.equiv.isEquivalence_functor
  have : upD.IsEquivalence := ULiftHom.equiv.isEquivalence_functor
  let upPB : CategoricalPullback (right.app ⟨b⟩).toFunctor (bottom.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
        ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.map
      (right.app ⟨b⟩).toFunctor (bottom.app ⟨b⟩).toFunctor
      upB upC upD
      ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor
      ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor
      (Iso.refl _) (Iso.refl _)
  have : upPB.IsEquivalence :=
    Stacks.CategoryTheory.induced_isEquivalence_of_isEquivalence
      (F := ((liftStrongTrans.{1} right).app ⟨b⟩).toFunctor)
      (G := ((liftStrongTrans.{1} bottom).app ⟨b⟩).toFunctor)
      (H := (right.app ⟨b⟩).toFunctor) (I := (bottom.app ⟨b⟩).toFunctor)
      upB upC upD (Iso.refl _) (Iso.refl _)
  let upSquare : upA ⋙ Φ_lift ≅ Φ ⋙ upPB :=
    NatIso.ofComponents
      (fun a => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        simp only [Functor.comp_obj, upPB, Stacks.CategoryTheory.Limits.CategoricalPullback.map_obj_iso_hom,
          Iso.refl_inv, NatTrans.id_app]
        erw [Category.id_comp, Category.comp_id]
        apply ULift.ext
        change (Pseudofunctor.StrongTrans.isoApp comm ⟨b⟩).hom.toNatTrans.app a =
          ((Pseudofunctor.StrongTrans.isoApp comm_lift ⟨b⟩).hom.toNatTrans.app a).down
        rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact hcomm ⟨b⟩ a))
      (fun {a₁ a₂} f => by
        apply CategoricalPullback.Hom.ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have : (Φ ⋙ upPB).IsEquivalence := Functor.isEquivalence_of_iso upSquare
  exact Functor.isEquivalence_of_comp_right Φ upPB

end HodgeAtoms.Stack
