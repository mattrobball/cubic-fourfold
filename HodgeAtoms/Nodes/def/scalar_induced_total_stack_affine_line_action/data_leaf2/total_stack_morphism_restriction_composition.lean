module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_composition_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_composition_fiber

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
@[blueprint "total_stack_morphism_restriction_composition"]
theorem totalStackMorphism_restriction_comp_app
    {T U V : C} (f : U ⟶ T) (g : V ⟶ U) (e : (totalStack P).obj ⟨op T⟩) :
    (totalStackMorphismRestrictionApp α (g ≫ f) e).hom ≫
        totalStackMapCompHom Q f g (induced(T).obj e) =
      induced(V).map (totalStackMapCompHom P f g e) ≫
        (totalStackMorphismRestrictionApp α g ((totalStackMap P f).obj e)).hom ≫
          (totalStackMap Q g).map (totalStackMorphismRestrictionApp α f e).hom := by
  have hbase := totalStackMorphism_restriction_comp_app_base α f g e
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase
    (totalStackMorphism_restriction_comp_app_fiber α f g e hbase)

end HodgeAtoms.Stack
