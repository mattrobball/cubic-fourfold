module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor.fibered_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor.shrink_homs

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

/-- A fibred category with locally small fibres is the Grothendieck construction of
a pseudofunctor with homs in the small universe. -/
@[blueprint "fibered_category_pseudofunctor"]
theorem fiberedCategory_hasPseudofunctor {C : Type u} [Category.{v} C]
    {E : Type w} [Category.{z} E] (p : E ⥤ C) [p.IsFibered]
    (h : ∀ b, LocallySmall.{r} (p.Fiber b)) :
    ∃ F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w},
      ∃ e : F.CoGrothendieck ≌ E,
        e.functor ⋙ p = Pseudofunctor.CoGrothendieck.forget F := by
  obtain ⟨G, hG, e, he⟩ := fiberedCategory_coGrothendieck_equivalence.{u, v, w, z, r} p h
  obtain ⟨F, e', he'⟩ := pseudofunctor_shrinkHoms_coGrothendieck.{u, v, w, z, r} G hG
  refine ⟨F, e'.trans e, ?_⟩
  rw [Equivalence.trans_functor, Functor.assoc, he, he']


end HodgeAtoms
