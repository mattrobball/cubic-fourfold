module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse
import Mathlib.CategoryTheory.Groupoid.Basic

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe v w

/-- Reversing arrows in a groupoid-valued presentation reflects equality. -/
theorem coGrothReverse_injective {C : Type*} [Category* C]
    (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,w}) [∀ U, IsGroupoid (Z.obj U)]
    {x y : Z.CoGrothendieck} :
    Function.Injective (coGrothReverse Z (x := x) (y := y)) := by
  let back : ((⟨op y.base, y.fiber⟩ : Z.Grothendieck) ⟶ ⟨op x.base, x.fiber⟩) →
      (x ⟶ y) := fun a => ⟨a.base.unop, inv a.fiber⟩
  have hb (f : x ⟶ y) : back (coGrothReverse Z f) = f := by
    rw [coGrothReverse_eq]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change inv (inv f.fiber) = f.fiber ≫ eqToHom _
    rw [IsIso.inv_inv, eqToHom_refl, Category.comp_id]
  intro f g h
  exact (hb f).symm.trans ((congrArg back h).trans (hb g))

end HodgeAtoms.Stack
