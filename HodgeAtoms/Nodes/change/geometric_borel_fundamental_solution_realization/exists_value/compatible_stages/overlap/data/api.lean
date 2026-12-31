module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
import all HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v₁ u₁ v₂ w

/-- The component of `overlapBaseCell` at an object `w` of the iterated 2-fibre product is the
composite of the inverse structure isomorphism of `w.fst`, the image of `w.iso` under `q`, and
the structure isomorphism of `w.snd`. -/
theorem overlapBaseCell_hom_app {X : Type u₁} [Category.{v₁} X]
    {D Q A C : LocallyDiscrete Xᵒᵖ ⥤ᵖ Cat.{v₂, max v₂ w}}
    (q : Q ⟶ D) (a : A ⟶ D) (c : C ⟶ D)
    (V : LocallyDiscrete Xᵒᵖ)
    (w : (TauCeti.Stack.twoFiberProduct.{w, v₂}
      (TauCeti.Stack.twoFiberProduct.fst.{w, v₂} q a)
      (TauCeti.Stack.twoFiberProduct.fst.{w, v₂} q c)).obj V) :
    (((overlapBaseCell.{v₁, u₁, v₂, w} q a c).hom.as.app V).toNatTrans.app w) =
      w.fst.iso.inv ≫ (q.app V).toFunctor.map w.iso.hom ≫ w.snd.iso.hom := by
  change 𝟙 _ ≫ w.fst.iso.inv ≫ 𝟙 _ ≫ (q.app V).toFunctor.map w.iso.hom ≫ 𝟙 _ ≫
    w.snd.iso.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  exact congrArg (w.fst.iso.inv ≫ (q.app V).toFunctor.map w.iso.hom ≫ ·)
    (Category.comp_id w.snd.iso.hom)

end HodgeAtoms.Stack
