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


/-- The transformation attached to the underlying presheaf map recovers the original
transformation, since its target has discrete fibres. -/
def mapNatTransHomOfStrongTransIso {C : Type u} [Category.{v} C] {X Y : Cᵒᵖ ⥤ Type w}
    (f : Pseudofunctor.ofPresheaf.{w + 1} X ⟶ Pseudofunctor.ofPresheaf.{w + 1} Y) :
    Iso (C := (Pseudofunctor.ofPresheaf.{w + 1} X) ⟶ (Pseudofunctor.ofPresheaf.{w + 1} Y))
      (Pseudofunctor.ofPresheafMap (homOfStrongTrans f)) f := by
  have equalHom (c : C) (p q : (Pseudofunctor.ofPresheaf.{w + 1} Y).obj ⟨op c⟩) (a b : p ⟶ q) :
      a = b := Subsingleton.elim _ _
  exact Pseudofunctor.StrongTrans.isoMk
    (fun c => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => by
        rcases x with ⟨⟨x⟩⟩
        exact Iso.refl _)
      (fun _ => equalHom c.as.unop _ _ _ _)))
    (by
      intro a b k
      ext x
      exact equalHom b.as.unop _ _ _ _)

end HodgeAtoms.Stack
