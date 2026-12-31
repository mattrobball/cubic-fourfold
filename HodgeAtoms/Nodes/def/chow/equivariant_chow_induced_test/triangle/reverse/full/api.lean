module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse

/-!
# Reversing the arrows of a total category is fully faithful
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₁ u₁

set_option backward.isDefEq.respectTransparency false

/-- Reversing the arrows of a total category with groupoid fibres is a full functor. -/
theorem coGrothendieckReverseFunctor_full {C : Type u₁} [Category.{v₁} C]
    (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (hZ : ∀ c : Cᵒᵖ, IsGroupoid (Z.obj ⟨c⟩)) :
    (coGrothendieckReverseFunctor Z hZ).Full := by
  constructor
  intro x y f
  exact ⟨(coGrothOfRev hZ (a := y.unop) (b := x.unop) f).op, coGrothRev_ofRev hZ f⟩

/-- Reversing the arrows of a total category with groupoid fibres is a faithful functor. -/
theorem coGrothendieckReverseFunctor_faithful {C : Type u₁} [Category.{v₁} C]
    (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (hZ : ∀ c : Cᵒᵖ, IsGroupoid (Z.obj ⟨c⟩)) :
    (coGrothendieckReverseFunctor Z hZ).Faithful := by
  constructor
  intro x y f g h
  exact Quiver.Hom.unop_inj (coGrothRev_injective hZ h)

end HodgeAtoms.Stack
