module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence

public section

universe u v u' v'

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- Every fibre functor of an equivalence of diagrams of Picard stacks is an equivalence. -/
theorem IsEquivalence.app_isEquivalence {B : Type u} [Category.{v} B]
    {P Q : PicardStackDiagram.{u, v, u', v'} B} {hP : P.Transition} {hQ : Q.Transition}
    {f : P.Hom Q hP hQ} (hf : PicardStackDiagram.IsEquivalence f) (X : LocallyDiscrete B) :
    (f.toStrongTrans.app X).toFunctor.IsEquivalence := by
  obtain ⟨g, ⟨e₁, h₁, -⟩, ⟨e₂, h₂, -⟩⟩ := hf
  have i₁ := h₁ X
  have i₂ := h₂ X
  let j₁ : (f.toStrongTrans.app X).toFunctor ⋙ (g.toStrongTrans.app X).toFunctor ≅ 𝟭 _ :=
    Cat.Hom.toNatIso (@asIso _ _ _ _ (e₁.app X) i₁)
  let j₂ : (g.toStrongTrans.app X).toFunctor ⋙ (f.toStrongTrans.app X).toFunctor ≅ 𝟭 _ :=
    Cat.Hom.toNatIso (@asIso _ _ _ _ (e₂.app X) i₂)
  exact (CategoryTheory.Equivalence.mk (f.toStrongTrans.app X).toFunctor
    (g.toStrongTrans.app X).toFunctor j₁.symm j₂).isEquivalence_functor

end HodgeAtoms.Stack.PicardStackDiagram
