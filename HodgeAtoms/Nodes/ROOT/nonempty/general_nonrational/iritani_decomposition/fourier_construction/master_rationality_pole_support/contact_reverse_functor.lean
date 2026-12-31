module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.reverse_injective

public noncomputable section
open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u v w z
abbrev contact_reverse_functor {C : Type u} [Category.{v} C]
    (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}) [∀ U, IsGroupoid (Z.obj U)] :
    Z.Grothendieckᵒᵖ ⥤ Z.CoGrothendieck where
  obj a := ⟨a.unop.base.unop, a.unop.fiber⟩
  map f := ⟨f.unop.base.unop, inv f.unop.fiber⟩
  map_id a := by
    apply coGrothReverse_injective Z
    rw [coGrothReverse_id, coGrothReverse_eq]
    change (⟨(𝟙 a.unop : a.unop ⟶ a.unop).base,
      inv (inv (𝟙 a.unop : a.unop ⟶ a.unop).fiber)⟩ : a.unop ⟶ a.unop) = _
    rw [IsIso.inv_inv]
    rfl
  map_comp {a b c} f g := by
    have rev {x y : Z.Grothendieck} (h : x ⟶ y) :
        coGrothReverse Z (x := ⟨y.base.unop,y.fiber⟩) (y := ⟨x.base.unop,x.fiber⟩)
          ⟨h.base.unop, inv h.fiber⟩ = h := by
      rw [coGrothReverse_eq]
      change (⟨h.base, inv (inv h.fiber)⟩ : x ⟶ y) = h
      rw [IsIso.inv_inv]
      rfl
    apply coGrothReverse_injective Z
    rw [coGrothReverse_comp]
    exact (rev (f ≫ g).unop).trans (congrArg₂ (· ≫ ·) (rev g.unop).symm (rev f.unop).symm)

end HodgeAtoms.Stack
