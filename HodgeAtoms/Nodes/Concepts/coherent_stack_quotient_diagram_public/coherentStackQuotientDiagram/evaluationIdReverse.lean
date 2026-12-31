module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

namespace Stack

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Reversing fibres of a morphism in the CoGrothendieck construction commutes with
postcomposition by a strong transformation between groupoid-valued pseudofunctors. -/
theorem coGrothendieck_reverse_eq {C : Type u} [Category C]
    {P Z W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    {t t' : P.CoGrothendieck}
    (hZ : ∀ X : LocallyDiscrete Cᵒᵖ, IsGroupoid (Z.obj X))
    (hW : ∀ X : LocallyDiscrete Cᵒᵖ, IsGroupoid (W.obj X))
    (d : P ⟶ Z) (e : Z ⟶ W) (m : t ⟶ t') :
    ({ base := ((Pseudofunctor.CoGrothendieck.map (d ≫ e)).map m).base.op,
       fiber := groupoidInv (hW ⟨op ((Pseudofunctor.CoGrothendieck.map (d ≫ e)).obj t).base⟩)
         ((Pseudofunctor.CoGrothendieck.map (d ≫ e)).map m).fiber } :
      (⟨op ((Pseudofunctor.CoGrothendieck.map (d ≫ e)).obj t').base,
        ((Pseudofunctor.CoGrothendieck.map (d ≫ e)).obj t').fiber⟩ :
          Pseudofunctor.Grothendieck W) ⟶
      (⟨op ((Pseudofunctor.CoGrothendieck.map (d ≫ e)).obj t).base,
        ((Pseudofunctor.CoGrothendieck.map (d ≫ e)).obj t).fiber⟩ :
          Pseudofunctor.Grothendieck W)) =
    (Pseudofunctor.Grothendieck.map e).map
      ({ base := ((Pseudofunctor.CoGrothendieck.map d).map m).base.op,
         fiber := groupoidInv (hZ ⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base⟩)
           ((Pseudofunctor.CoGrothendieck.map d).map m).fiber } :
        (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t').base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t').fiber⟩ :
            Pseudofunctor.Grothendieck Z) ⟶
        (⟨op ((Pseudofunctor.CoGrothendieck.map d).obj t).base,
          ((Pseudofunctor.CoGrothendieck.map d).obj t).fiber⟩ :
            Pseudofunctor.Grothendieck Z)) := by
  refine grothHom_ext ?_ ?_
  · rfl
  · dsimp only
    simp only [Pseudofunctor.CoGrothendieck.map_map_fiber,
      Pseudofunctor.Grothendieck.map_map_fiber]
    refine heq_of_eq ?_
    rw [groupoidInv_comp, groupoidInv_catHom,
      Pseudofunctor.StrongTrans.comp_naturality_inv_app]
    simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_map]
    rw [← groupoidInv_map (hZ ⟨op t.base⟩) (hW ⟨op t.base⟩) ((e.app ⟨op t.base⟩).toFunctor)]
    rw [groupoidInv_comp, groupoidInv_catHom, Functor.map_comp, Category.assoc]
    rfl

end Stack

end HodgeAtoms

end
