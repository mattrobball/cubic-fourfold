module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section

open CategoryTheory Opposite
open scoped Bicategory

universe w z v u

namespace HodgeAtoms.Stack

variable {B : Type u} [Category.{v} B] (P : LocallyDiscrete B ⥤ᵖ Cat.{w, z})
  [∀ b, IsGroupoid (P.obj b)]

/-- The Grothendieck section functor along the double-opposite identification is fully
faithful: an arrow between its values is the image of a unique arrow, namely the one with
the base arrow inverted and the fibre arrow inverted. -/
noncomputable def grothSectionFunctor_unopUnop_fullyFaithful :
    (grothSectionFunctor P (unopUnop B)).FullyFaithful := by
  have key : ∀ {z' z : ((unopUnop B).toPseudofunctor.comp P).CoGrothendieck}
      (k : (grothSectionFunctor P (unopUnop B)).obj (op z') ⟶
        (grothSectionFunctor P (unopUnop B)).obj (op z)),
      ∃! h : z ⟶ z', h.base = k.base.op ∧
        (grothSectionFunctor P (unopUnop B)).map h.op = k := by
    intro z' z k
    refine grothSectionFunctor_existsUnique_map P (unopUnop B) k.base.op k ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine { preimage := ?_, map_preimage := ?_, preimage_map := ?_ }
  · intro X Y k
    exact (Classical.choose (@key X.unop Y.unop k).exists).op
  · intro X Y k
    exact (Classical.choose_spec (@key X.unop Y.unop k).exists).2
  · intro X Y φ
    have huniq := (@key X.unop Y.unop
      ((grothSectionFunctor P (unopUnop B)).map φ)).unique
      (Classical.choose_spec (@key X.unop Y.unop
        ((grothSectionFunctor P (unopUnop B)).map φ)).exists) ⟨rfl, rfl⟩
    exact congrArg Quiver.Hom.op huniq

end HodgeAtoms.Stack
