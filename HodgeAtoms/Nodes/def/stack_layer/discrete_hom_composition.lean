module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.Descent.Discrete

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u

attribute [local instance] CategoryTheory.uliftCategory

/-- Passing to the presheaf map preserves identities and composition and sends invertibly
modified transformations to equal presheaf maps. -/
@[blueprint "discrete_hom_composition"]
theorem homOfStrongTrans_functorial {C : Type u} [Category.{v} C] :
    (∀ (X : Cᵒᵖ ⥤ Type w),
      homOfStrongTrans (𝟙 (Pseudofunctor.ofPresheaf.{w + 1} X)) = 𝟙 X) ∧
    (∀ {X Y Z : Cᵒᵖ ⥤ Type w}
      (f : Pseudofunctor.ofPresheaf.{w + 1} X ⟶ Pseudofunctor.ofPresheaf.{w + 1} Y)
      (g : Pseudofunctor.ofPresheaf.{w + 1} Y ⟶ Pseudofunctor.ofPresheaf.{w + 1} Z),
      homOfStrongTrans (f ≫ g) = homOfStrongTrans f ≫ homOfStrongTrans g) ∧
    (∀ {X Y : Cᵒᵖ ⥤ Type w}
      {f g : Pseudofunctor.ofPresheaf.{w + 1} X ⟶ Pseudofunctor.ofPresheaf.{w + 1} Y}, (f ≅ g) →
      homOfStrongTrans f = homOfStrongTrans g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    ext c x
    rfl
  · intro X Y Z f g
    ext c x
    rfl
  · intro X Y f g e
    ext c x
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((e.hom.as.app ⟨c⟩).toNatTrans.app ⟨⟨x⟩⟩)


end HodgeAtoms.Stack
