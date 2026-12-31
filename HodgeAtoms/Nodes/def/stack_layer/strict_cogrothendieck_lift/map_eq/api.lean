module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
import all HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift

/-! # The arrows of the functor given by lifting data -/

public section

open CategoryTheory Opposite
open scoped Bicategory

universe w w' v v' u u'

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {K : Cᵒᵖ ⥤ Cat.{w, w'}} {D : Type u'} [Category.{v'} D]
  {β : D ⥤ C}

/-- The arrow of the lifted functor over `f` is the pair of `β f` and the comparison over `f`. -/
@[blueprint "strict_cogrothendieck_lift_map_eq"]
theorem StrictLiftData.functor_map_eq (L : StrictLiftData K β) {a b : D} (f : a ⟶ b) :
    L.functor.map f = eqToHom (L.functor_obj a) ≫
      (⟨β.map f, L.hom f⟩ :
        (⟨β.obj a, L.pt a⟩ : (strictPseudofunctor K).CoGrothendieck) ⟶ ⟨β.obj b, L.pt b⟩) ≫
      eqToHom (L.functor_obj b).symm := by
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end HodgeAtoms.Stack
