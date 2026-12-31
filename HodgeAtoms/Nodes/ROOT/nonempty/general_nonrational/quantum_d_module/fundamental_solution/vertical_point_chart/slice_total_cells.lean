module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.slice_total
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

/-! # Comparison cells of the functors of total categories over a slice -/

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}}

section
variable {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} {X Y : SchPseudofunctor.{0}}

/-- Isomorphic transformations give functors isomorphic over the base. -/
theorem exists_sliceTotal_iso
    {j j' : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})} (k : j ≅ j') :
    ∃ ε : sliceTotal j ≅ sliceTotal j', ∀ x,
      (Pseudofunctor.CoGrothendieck.forget X).map (ε.hom.app x) =
        (sliceTotalBase j).hom.app x ≫ (sliceTotalBase j').inv.app x :=
  ⟨sliceTotalIso k, fun x => by
    simp only [Pseudofunctor.CoGrothendieck.forget_map, sliceTotalIso_hom_app_base,
      sliceTotalBase_hom_app, sliceTotalBase_inv_app, eqToHom_trans, sliceTotal_obj_base,
      sliceTotal_forget_obj, forget_over_obj, eqToHom_self]⟩

/-- Composition with the restriction of a transformation of pseudofunctors on all schemes. -/
theorem exists_sliceTotal_whisker
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) (f : X ⟶ Y) :
    ∃ ε : sliceTotal (X := Y) (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
          (liftStrongTrans.{1} f)) ≅ sliceTotal j ⋙ Pseudofunctor.CoGrothendieck.map f, ∀ x,
      (Pseudofunctor.CoGrothendieck.forget Y).map (ε.hom.app x) =
        (sliceTotalBase (X := Y) (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft
          (liftStrongTrans.{1} f))).hom.app x ≫ (sliceTotalBase j).inv.app x :=
  ⟨sliceTotalWhiskerIso j f, fun x => by
    simp only [Pseudofunctor.CoGrothendieck.forget_map, sliceTotalWhiskerIso_hom_app_base,
      sliceTotalBase_hom_app, sliceTotalBase_inv_app, eqToHom_trans, sliceTotal_obj_base,
      sliceTotal_comp_obj_base, sliceTotal_forget_obj, forget_over_obj, eqToHom_self]⟩

/-- Isomorphic transformations give functors isomorphic over the base. -/
theorem exists_sliceTotalDown_iso {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {j j' : F₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X} (k : j ≅ j') :
    ∃ ε : sliceTotalDown j ≅ sliceTotalDown j', ∀ x,
      (Pseudofunctor.CoGrothendieck.forget X).map (ε.hom.app x) =
        (sliceTotalDownBase j).hom.app x ≫ (sliceTotalDownBase j').inv.app x :=
  ⟨sliceTotalDownIso k, fun x => by
    simp only [Pseudofunctor.CoGrothendieck.forget_map, sliceTotalDownIso_hom_app_base,
      sliceTotalDownBase_hom_app, sliceTotalDownBase_inv_app, eqToHom_trans,
      sliceTotalDown_obj_base, sliceTotalDown_forget_obj, forget_overDown_obj, eqToHom_self]⟩

/-- Composition with the restriction of a transformation of pseudofunctors on all schemes. -/
theorem exists_sliceTotalDown_whisker {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (j : F₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X) (f : X ⟶ Y) :
    ∃ ε : sliceTotalDown (X := Y) (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f) ≅
        sliceTotalDown j ⋙ Pseudofunctor.CoGrothendieck.map f, ∀ x,
      (Pseudofunctor.CoGrothendieck.forget Y).map (ε.hom.app x) =
        (sliceTotalDownBase (X := Y)
            (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f)).hom.app x ≫
          (sliceTotalDownBase j).inv.app x :=
  ⟨sliceTotalDownWhiskerIso j f, fun x => by
    simp only [Pseudofunctor.CoGrothendieck.forget_map, sliceTotalDownWhiskerIso_hom_app_base,
      sliceTotalDownBase_hom_app, sliceTotalDownBase_inv_app, eqToHom_trans,
      sliceTotalDown_obj_base, sliceTotalDown_comp_obj_base, sliceTotalDown_forget_obj,
      forget_overDown_obj, eqToHom_self]⟩

/-- A transformation which is fibrewise the universe lift of `i`, compatibly with restriction,
gives the same functor of total categories as `i`. -/
theorem exists_sliceTotal_iso_down {F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (i : F₀ ⟶ (Over.forget S).op.toPseudofunctor.comp X)
    (j : F₀.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1}))
    (e : ∀ T, j.app T ≅ (liftStrongTrans.{1} i).app T)
    (he : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (F₀.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})).map f) :
    ∃ ε : sliceTotal j ≅ sliceTotalDown i, ∀ x,
      (Pseudofunctor.CoGrothendieck.forget X).map (ε.hom.app x) =
        (sliceTotalBase j).hom.app x ≫ (sliceTotalDownBase i).inv.app x :=
  ⟨NatIso.ofComponents (sliceTotalIsoDownComponent e)
    (fun {x y} φ => sliceTotalIsoDownComponent_naturality e he φ), fun x => by
    simp only [NatIso.ofComponents_hom_app, Pseudofunctor.CoGrothendieck.forget_map,
      sliceTotalIsoDownComponent_hom_base, sliceTotalBase_hom_app, sliceTotalDownBase_inv_app,
      eqToHom_trans, sliceTotal_obj_base, sliceTotalDown_obj_base, sliceTotal_forget_obj,
      sliceTotalDown_forget_obj, forget_over_obj, forget_overDown_obj, eqToHom_self]⟩

/-- Composition with a transformation of pseudofunctors on the slice. -/
theorem exists_sliceTotal_comp (k : G ⟶ F)
    (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})) :
    ∃ ε : sliceTotal (k ≫ j) ≅ Pseudofunctor.CoGrothendieck.map k ⋙ sliceTotal j, ∀ x,
      (Pseudofunctor.CoGrothendieck.forget X).map (ε.hom.app x) =
        (sliceTotalBase (k ≫ j)).hom.app x ≫
          (sliceTotalBase j).inv.app ((Pseudofunctor.CoGrothendieck.map k).obj x) :=
  ⟨sliceTotalCompIso k j, fun x => by
    simp only [Pseudofunctor.CoGrothendieck.forget_map, sliceTotalCompIso_hom_app_base,
      sliceTotalBase_hom_app, sliceTotalBase_inv_app, eqToHom_trans, sliceTotal_obj_base,
      comp_map_sliceTotal_obj_base, sliceTotal_forget_obj, forget_over_obj,
      Pseudofunctor.CoGrothendieck.map_obj_base, eqToHom_self]⟩
end

end HodgeAtoms.Stack
