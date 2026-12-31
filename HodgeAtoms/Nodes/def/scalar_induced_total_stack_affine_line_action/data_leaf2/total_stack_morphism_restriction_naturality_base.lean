module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  (α : P ⟶ Q)

local notation "induced(" T ")" =>
  Pseudofunctor.CoGrothendieck.map
    (Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (ι X T))) α)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_morphism_restriction_naturality_base"]
theorem totalStackMorphism_restriction_naturality_base
    {T U : C} (f : U ⟶ T) {e e' : (totalStack P).obj ⟨op T⟩} (k : e ⟶ e') :
    ((totalStackMap P f ⋙ induced(U)).map k ≫
        (totalStackMorphismRestrictionApp α f e').hom).base =
      ((totalStackMorphismRestrictionApp α f e).hom ≫
        (induced(T) ⋙ totalStackMap Q f).map k).base := by
  simp [totalStackMorphismRestrictionApp, totalStackMap, totalStackMapHom]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end HodgeAtoms.Stack
