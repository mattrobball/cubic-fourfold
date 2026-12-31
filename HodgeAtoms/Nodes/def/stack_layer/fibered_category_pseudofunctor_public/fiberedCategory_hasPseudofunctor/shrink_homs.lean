module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.shrink_homs_total_comparison

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

section ShrinkHomsPseudofunctor

variable {C : Type u} [Category.{v} C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{z, w})
  [∀ T : LocallyDiscrete Cᵒᵖ, LocallySmall.{r} (F.obj T)]

private instance shrinkHomsTotalComparison_faithful :
    (Stack.shrinkHomsTotalComparison (Q := F)).Faithful where
  map_injective {X Y} {f g} h := by
    obtain ⟨hb, hf⟩ := (CoGrothendieck.Hom.ext_iff _ _).1 h
    refine CoGrothendieck.Hom.ext _ _ hb ?_
    apply (ShrinkHoms.inverse (F.obj ⟨op X.base⟩)).map_injective
    erw [Functor.map_comp, eqToHom_map]
    exact hf

private instance shrinkHomsTotalComparison_full :
    (Stack.shrinkHomsTotalComparison (Q := F)).Full where
  map_surjective {X Y} φ := by
    refine ⟨⟨φ.base, (ShrinkHoms.functor (F.obj ⟨op X.base⟩)).map φ.fiber⟩, ?_⟩
    refine CoGrothendieck.Hom.ext _ _ rfl ?_
    exact (Stack.shrinkHoms_inverse_map_functor_map φ.fiber).trans (Category.comp_id _).symm

private instance shrinkHomsTotalComparison_essSurj :
    (Stack.shrinkHomsTotalComparison (Q := F)).EssSurj where
  mem_essImage X := ⟨⟨X.base, ShrinkHoms.toShrinkHoms X.fiber⟩, ⟨Iso.refl _⟩⟩

/-- Comparing with the pseudofunctor with shrunk homs is an equivalence of total categories. -/
@[blueprint "HodgeAtoms.shrinkHomsTotalComparison_isEquivalence"]
instance shrinkHomsTotalComparison_isEquivalence :
    (Stack.shrinkHomsTotalComparison (Q := F)).IsEquivalence where

end ShrinkHomsPseudofunctor

/-- The homs of a pseudofunctor with locally small values can be shrunk to the small universe
without changing its Grothendieck construction over the base. -/
@[blueprint "pseudofunctor_shrink_homs_coGrothendieck"]
theorem pseudofunctor_shrinkHoms_coGrothendieck {C : Type u} [Category.{v} C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{z, w})
    (h : ∀ b : C, LocallySmall.{r} (F.obj ⟨Opposite.op b⟩)) :
    ∃ F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w},
      ∃ e : F'.CoGrothendieck ≌ F.CoGrothendieck,
        e.functor ⋙ Pseudofunctor.CoGrothendieck.forget F =
          Pseudofunctor.CoGrothendieck.forget F' := by
  have : ∀ T : LocallyDiscrete Cᵒᵖ, LocallySmall.{r} (F.obj T) := fun T => h T.as.unop
  exact ⟨Stack.Pseudofunctor.shrinkHoms F,
    (Stack.shrinkHomsTotalComparison F).asEquivalence, rfl⟩

end HodgeAtoms
