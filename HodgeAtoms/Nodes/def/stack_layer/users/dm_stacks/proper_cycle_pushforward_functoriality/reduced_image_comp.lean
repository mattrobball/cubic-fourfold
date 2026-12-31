module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.dense_image_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.comp_iso_chain
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

/-!
# The reduced image of a composite
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `W`, `V₁` be integral closed substacks of stacks `X`, `Y` over `B`, and `V₂`, `V₃` integral
closed substacks of a stack `Z` over `B`. Let `p : X ⟶ Y`, `q : Y ⟶ Z`, `r₁ : W ⟶ V₁`,
`r₂ : V₁ ⟶ V₂`, `t : W ⟶ V₃` be morphisms over `B` such that `r₁`, `r₂`, `t` have dense image on
point spaces, `r₁` followed by the inclusion of `V₁` is isomorphic to the inclusion of `W` followed
by `p`, `r₂` followed by the inclusion of `V₂` is isomorphic to the inclusion of `V₁` followed by
`q`, and `t` followed by the inclusion of `V₃` is isomorphic to the inclusion of `W` followed by `p`
and `q`. Then `V₃ = V₂`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_comp"]
theorem reducedImage_comp {B : Scheme.{u}} {X Y Z : StackOver B}
    (W : IntegralClosedSubstack X) (V₁ : IntegralClosedSubstack Y)
    (V₂ V₃ : IntegralClosedSubstack Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (r₁ : StackOver.Hom (W.W.toStackOver X) (V₁.W.toStackOver Y))
    (r₂ : StackOver.Hom (V₁.W.toStackOver Y) (V₂.W.toStackOver Z))
    (t : StackOver.Hom (W.W.toStackOver X) (V₃.W.toStackOver Z))
    (e : ((show W.W.toStack.toSchPseudofunctor ⟶ V₃.W.toStack.toSchPseudofunctor from t.left) ≫
        (show V₃.W.toStack.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
          (V₃.W.inclusionOver Z).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        (W.W.inclusionOver X).left) ≫
        ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left) ≫
          (show Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left)))
    (e₁ : ((show W.W.toStack.toSchPseudofunctor ⟶ V₁.W.toStack.toSchPseudofunctor from r₁.left) ≫
        (show V₁.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V₁.W.inclusionOver Y).left)) ≅
      (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        (W.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))
    (e₂ : ((show V₁.W.toStack.toSchPseudofunctor ⟶ V₂.W.toStack.toSchPseudofunctor from r₂.left) ≫
        (show V₂.W.toStack.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
          (V₂.W.inclusionOver Z).left)) ≅
      (show V₁.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (V₁.W.inclusionOver Y).left) ≫
        (show Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left))
    (ht : @Dense (dmFiniteTypeProperStacks.points V₃.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V₃.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V₃.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (t.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hr₁ : @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r₁.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hr₂ : @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
      {y | ∃ a : StackFieldPoint V₁.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r₂.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    V₃ = V₂ := by
  obtain ⟨c⟩ := (compIsoChain e e₁ e₂).2
  let s : (W.W.toStackOver X).toOver ⟶ (V₂.W.toStackOver Z).toOver :=
    (show (W.W.toStackOver X).toOver ⟶ (V₁.W.toStackOver Y).toOver from r₁) ≫
      (show (V₁.W.toStackOver Y).toOver ⟶ (V₂.W.toStackOver Z).toOver from r₂)
  exact reducedImage_unique W V₃ V₂ t s ⟨c⟩ ht (denseImage_comp W V₁ V₂ r₁ r₂ hr₁ hr₂)

end HodgeAtoms.Stack
