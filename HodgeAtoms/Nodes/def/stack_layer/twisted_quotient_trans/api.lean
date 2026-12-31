module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.twisted_quotient_trans
import all HodgeAtoms.Nodes.«def».stack_layer.twisted_quotient_trans

/-! # Unfolding equation for `verticalFiber` -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

universe u v w z

namespace HodgeAtoms.Stack

/-- Unfolding equation for `verticalFiber`. -/
theorem verticalFiber_eq {C : Type u} [Category.{v} C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} {U : C} {y : Z.obj ⟨op U⟩}
    (φ : (⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩) (hφ : φ.base = 𝟙 U) :
    verticalFiber (Z := Z) φ hφ =
      φ.fiber ≫ eqToHom (by rw [hφ]; rfl) ≫ (Z.mapId ⟨op U⟩).hom.toNatTrans.app y := by
  rfl

end HodgeAtoms.Stack
