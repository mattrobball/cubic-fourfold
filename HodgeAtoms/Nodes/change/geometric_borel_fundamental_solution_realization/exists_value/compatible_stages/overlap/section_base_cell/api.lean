module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
import all HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data

public noncomputable section

open CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe v₁ u₁ v₂ w

/-- Componentwise evaluation of `overlapBaseCell` on an object of the iterated 2-fibre product. -/
theorem overlap_section_baseCell_hom_app {X : Type u₁} [Category.{v₁} X]
    {D Q A C : LocallyDiscrete Xᵒᵖ ⥤ᵖ Cat.{v₂, max v₂ w}}
    (q : Q ⟶ D) (a : A ⟶ D) (c : C ⟶ D)
    (U : LocallyDiscrete Xᵒᵖ)
    (x : (TauCeti.Stack.twoFiberProduct.{w, v₂}
      (TauCeti.Stack.twoFiberProduct.fst.{w, v₂} q a)
      (TauCeti.Stack.twoFiberProduct.fst.{w, v₂} q c)).obj U) :
    ((overlapBaseCell.{v₁, u₁, v₂, w} q a c).hom.as.app U).toNatTrans.app x =
      x.fst.iso.inv ≫ (q.app U).toFunctor.map x.iso.hom ≫ x.snd.iso.hom := by
  simp only [overlapBaseCell, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Cat.associator_hom, Cat.associator_inv,
    Cat.Hom.toNatTrans_id, Cat.Hom.toNatTrans_comp,
    Cat.whiskerLeft_app, Cat.whiskerRight_app,
    NatTrans.comp_app, NatTrans.id_app,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
    TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
  change 𝟙 _ ≫ x.fst.iso.inv ≫ 𝟙 _ ≫ (q.app U).toFunctor.map x.iso.hom ≫ 𝟙 _ ≫
    x.snd.iso.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
