module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {C : Type 1} [Category.{0} C] (Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 1})
  [∀ U : LocallyDiscrete Cᵒᵖ, LocallySmall.{0} (Q.obj U)]

/-- Removing identity maps around two equal maps, first shape. -/
theorem id_comp_eq_comp_id_id {D : Type*} [Category D] {X Y : D} {p q : X ⟶ Y} (h : p = q) :
    𝟙 X ≫ p = q ≫ 𝟙 Y ≫ 𝟙 Y := by
  rw [h, Category.id_comp, Category.comp_id, Category.comp_id]

/-- Removing identity maps around two equal maps, second shape. -/
theorem id_comp_eq_comp_ids {D : Type*} [Category D] {X Y : D} {p q : X ⟶ Y} {e : Y ⟶ Y}
    (h : p = q) (he : e = 𝟙 Y) :
    𝟙 X ≫ p = q ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ e ≫ 𝟙 Y := by
  rw [h, he, Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id,
    Category.comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- For a pseudofunctor `Q` whose values are locally small categories, the universe lift of the
pseudofunctor with shrunk morphism sets maps to the lift of `Q`, by an equivalence at each
object. -/
theorem exists_shrinkLift_comparison :
    ∃ η : ((Pseudofunctor.shrinkHoms.{0} Q).comp catObjectULift.{2, 0, 1}).comp
          catULift.{1, 0, 2} ⟶ Q.comp catObjectULift.{2, 1, 1},
      ∀ U : LocallyDiscrete Cᵒᵖ, (η.app U).toFunctor.IsEquivalence := by
  let T : ∀ a : LocallyDiscrete Cᵒᵖ,
      ULiftHom.{1} (ULift.{2} (ShrinkHoms (Q.obj a))) ⥤ ULift.{2} (Q.obj a) := fun a =>
    ULiftHom.down ⋙ ULift.downFunctor ⋙ ShrinkHoms.inverse (Q.obj a) ⋙ ULift.upFunctor
  refine ⟨{ app := fun a => (T a).toCatHom
            naturality := fun {a b} f => Cat.Hom.isoMk (NatIso.ofComponents
              (fun x => Iso.refl _) ?_)
            naturality_naturality := ?_
            naturality_id := ?_
            naturality_comp := ?_ }, fun U => ?_⟩
  · intro x y φ
    exact (Category.comp_id _).trans ((shrinkHoms_inverse_map_functor_map (C := Q.obj b)
      ((Q.map f).toFunctor.map ((T a).map φ))).trans (Category.id_comp _).symm)
  · intro a b f g η
    apply Cat.Hom₂.ext
    ext x
    exact (Category.comp_id _).trans ((shrinkHoms_inverse_map_functor_map (C := Q.obj b)
      ((Q.map₂ η).toNatTrans.app ((T a).obj x).down)).trans (Category.id_comp _).symm)
  · intro a
    apply Cat.Hom₂.ext
    ext x
    have h1 : ((Q.comp catObjectULift.{2, 1, 1}).mapId a).hom.toNatTrans.app ((T a).obj x) =
        (ULift.upFunctor : Q.obj a ⥤ ULift.{2} (Q.obj a)).map ((Q.mapId a).hom.toNatTrans.app ((T a).obj x).down) :=
      Category.comp_id _
    have h2 : ((((Pseudofunctor.shrinkHoms.{0} Q).comp catObjectULift.{2, 0, 1}).comp
          catULift.{1, 0, 2}).mapId a).hom.toNatTrans.app x =
        ULiftHom.up.map (ULift.upFunctor.map ((ShrinkHoms.functor (Q.obj a)).map
          ((Q.mapId a).hom.toNatTrans.app ((T a).obj x).down))) :=
      (Category.comp_id _).trans (congrArg ULiftHom.up.map (Category.comp_id _))
    refine id_comp_eq_comp_id_id (h1.trans (Eq.trans ?_ (congrArg (T a).map h2).symm))
    exact (shrinkHoms_inverse_map_functor_map (C := Q.obj a) _).symm
  · intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    have h1 : ((Q.comp catObjectULift.{2, 1, 1}).mapComp f g).hom.toNatTrans.app ((T a).obj x) =
        (ULift.upFunctor : Q.obj c ⥤ ULift.{2} (Q.obj c)).map ((Q.mapComp f g).hom.toNatTrans.app ((T a).obj x).down) :=
      Category.comp_id _
    have h2 : ((((Pseudofunctor.shrinkHoms.{0} Q).comp catObjectULift.{2, 0, 1}).comp
          catULift.{1, 0, 2}).mapComp f g).hom.toNatTrans.app x =
        ULiftHom.up.map (ULift.upFunctor.map ((ShrinkHoms.functor (Q.obj c)).map
          ((Q.mapComp f g).hom.toNatTrans.app ((T a).obj x).down))) :=
      (Category.comp_id _).trans (congrArg ULiftHom.up.map (Category.comp_id _))
    refine id_comp_eq_comp_ids (h1.trans (Eq.trans ?_ (congrArg (T c).map h2).symm)) ?_
    · exact (shrinkHoms_inverse_map_functor_map (C := Q.obj c) _).symm
    · exact ((Q.comp catObjectULift.{2, 1, 1}).map g).toFunctor.map_id _
  · exact (ULiftHom.equiv.symm.trans (ULift.equivalence.symm.trans
      ((ShrinkHoms.equivalence (Q.obj U)).symm.trans ULift.equivalence))).isEquivalence_functor

end HodgeAtoms.Stack
