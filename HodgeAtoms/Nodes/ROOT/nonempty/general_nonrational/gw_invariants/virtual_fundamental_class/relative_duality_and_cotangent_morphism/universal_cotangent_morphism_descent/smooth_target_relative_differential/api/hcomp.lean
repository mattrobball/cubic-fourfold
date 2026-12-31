module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

public section

open CategoryTheory Bicategory

universe u

variable {B : Type u} [Bicategory B]
variable {a b c d e f : B}
variable {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
variable {r₁ : b ⟶ a} {r₂ : e ⟶ d} {r₃ : c ⟶ b} {r₄ : f ⟶ e}

/-- The isomorphism for a pasted right-adjoint square is the associator-and-whiskering paste. -/
@[blueprint "right_adjoint_square_hcomp_iso_paste"]
theorem rightAdjointSquare_hcomp_iso_paste
    (α : r₁ ≫ g ≅ h ≫ r₂) (β : r₃ ≫ h ≅ k ≫ r₄)
    (hIso : IsIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp α.hom β.hom)) :
    asIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp α.hom β.hom) =
      associator r₃ r₁ g ≪≫ whiskerLeftIso r₃ α ≪≫
        (associator r₃ h r₂).symm ≪≫ whiskerRightIso β r₂ ≪≫
        associator k r₄ r₂ := by
  apply Iso.ext
  rfl

end
