module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibre.api.total_stack_map_hom_base
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

public noncomputable section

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
@[blueprint "total_stack_morphism_restriction_composition_base"]
theorem totalStackMorphism_restriction_comp_app_base
    {T U V : C} (f : U ⟶ T) (g : V ⟶ U) (e : (totalStack P).obj ⟨op T⟩) :
    ((totalStackMorphismRestrictionApp α (g ≫ f) e).hom ≫
        totalStackMapCompHom Q f g (induced(T).obj e)).base =
      (induced(V).map (totalStackMapCompHom P f g e) ≫
        (totalStackMorphismRestrictionApp α g ((totalStackMap P f).obj e)).hom ≫
          (totalStackMap Q g).map (totalStackMorphismRestrictionApp α f e).hom).base := by
  cases e with
  | mk base fiber =>
    let e : (totalStack P).obj ⟨op T⟩ := ⟨base, fiber⟩
    have hα :
        ((Pseudofunctor.CoGrothendieck.map
          ((ι X T).op.toPseudofunctor.whiskerLeft α)).obj e).base = base := by rfl
    simp [totalStackMorphismRestrictionApp, totalStackMapCompHom_eq,
      totalStackMap, totalStackMapHom_base, Pseudofunctor.CoGrothendieck.ι_map_base,
      Pseudofunctor.CoGrothendieck.map_map_base]
    have hnat := (X.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.naturality
      (eqToHom hα)
    convert hnat.symm using 1
    all_goals first | rfl | simp [Category.id_comp, Category.comp_id]
    change 𝟙 ((X.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj base) ≫
        (X.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app base =
      (X.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app base
    simp
    change (X.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app base ≫
        𝟙 ((X.map g.op.toLoc).toFunctor.obj ((X.map f.op.toLoc).toFunctor.obj base)) ≫
          (X.map g.op.toLoc).toFunctor.map
            (𝟙 ((X.map f.op.toLoc).toFunctor.obj base)) =
      (X.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app base
    simp

end HodgeAtoms.Stack
