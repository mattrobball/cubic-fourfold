module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.cone_slice_casts
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.reassoc_lift_eval

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The component of the equality transport along the symmetric reassociation of
pseudofunctor composition is the identity functor. -/
theorem eqToHom_comp_assoc_symm_app
    {S : Scheme.{0}}
    (abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (eqToHom (pseudofunctor_comp_assoc abs V catULift.{1}).symm :
      abs.comp (V.comp catULift.{1}) ⟶ (abs.comp V).comp catULift.{1}).app T =
      𝟙 (((abs.comp V).comp catULift.{1}).obj T) := by
  rw [eqToHom_pf_app]
  have h : congrArg (fun K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1} => K.obj T)
      (pseudofunctor_comp_assoc abs V catULift.{1}).symm = rfl := Subsingleton.elim _ _
  rw [h]
  exact eqToHom_refl _ _

set_option backward.isDefEq.respectTransparency false in
/-- The component of the equality transport along reassociation of pseudofunctor
composition is the identity functor. -/
theorem eqToHom_comp_assoc_app
    {S : Scheme.{0}}
    (abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (eqToHom (pseudofunctor_comp_assoc abs V catULift.{1}) :
      (abs.comp V).comp catULift.{1} ⟶ abs.comp (V.comp catULift.{1})).app T =
      𝟙 ((abs.comp (V.comp catULift.{1})).obj T) := by
  rw [eqToHom_pf_app]
  have h : congrArg (fun K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1} => K.obj T)
      (pseudofunctor_comp_assoc abs V catULift.{1}) = rfl := Subsingleton.elim _ _
  rw [h]
  exact eqToHom_refl _ _

set_option backward.isDefEq.respectTransparency false in
/-- Componentwise, the reassociated universe lift of `abs.whiskerLeft fst` agrees with
the reassociated whiskering of `liftStrongTrans fst` as strong transformations. -/
theorem liftStrongTrans_whiskerLeft_app_eq
    {S : Scheme.{0}}
    (abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    {V Mabs : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (fst : V ⟶ Mabs) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    ((liftStrongTrans.{1} (abs.whiskerLeft fst) ≫
        eqToHom (pseudofunctor_comp_assoc abs Mabs catULift.{1}) ≫
        abs.whiskerLeft (𝟙 (Mabs.comp catULift.{1}))).app T) =
      ((eqToHom (pseudofunctor_comp_assoc abs V catULift.{1}) ≫
        abs.whiskerLeft (liftStrongTrans.{1} fst)).app T) := by
  apply Cat.Hom.ext
  have hL := liftStrongTrans_comp_eqToHom_comp_whiskerLeft_app
    (π := abs) (A := abs.comp V) (M := Mabs) (N := Mabs.comp catULift.{1})
    (d := abs.whiskerLeft fst)
    (ha := pseudofunctor_comp_assoc abs Mabs catULift.{1})
    (W := 𝟙 (Mabs.comp catULift.{1})) (a := T)
  rw [hL]
  rw [Pseudofunctor.StrongTrans.comp_app]
  simp only [CategoryTheory.Cat.Hom.comp_toFunctor,
    Pseudofunctor.StrongTrans.categoryStruct_id_app,
    Pseudofunctor.whiskerLeft_app, liftStrongTrans_app,
    HodgeAtoms.Stack.catULift_map_toFunctor]
  rw [eqToHom_comp_assoc_app]
  rfl

end HodgeAtoms.Stack
