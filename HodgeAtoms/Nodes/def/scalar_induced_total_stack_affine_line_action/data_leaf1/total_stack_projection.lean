module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_restriction_public.totalStackMapCompHom.api

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_projection"]
def totalStackProj : totalStack P ⟶ X where
  app b := Functor.toCatHom.{v, u} (Pseudofunctor.CoGrothendieck.forget _)
  naturality {a b} u := Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
  naturality_naturality {a b u v} η := by
    obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    ext x
    simp
  naturality_id a := by
    ext x
    simp [totalStack, totalStackMapId, totalStackMapIdHom]
    rfl
  naturality_comp u v := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    let comparison := (X.mapComp u v).hom.toNatTrans.app x.base
    change 𝟙 _ ≫ comparison = (totalStackMapCompHom P u.as.unop v.as.unop x).base ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (X.map v).toFunctor.map (𝟙 ((X.map u).toFunctor.obj x.base)) ≫ 𝟙 _
    rw [totalStackMapCompHom_eq]
    rw [(X.map v).toFunctor.map_id ((X.map u).toFunctor.obj x.base)]
    simp only [Category.id_comp, Category.comp_id]
    exact (Category.comp_id comparison).symm

end HodgeAtoms.Stack
