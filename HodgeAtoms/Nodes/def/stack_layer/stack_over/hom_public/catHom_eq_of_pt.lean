module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

/-! # Morphisms of stacks over `S`

A morphism of stacks over `S` is a morphism of the underlying stacks in groupoids that preserves
structure maps.  We represent stacks over `S` as objects of the over category on `h_S` in the
category of stacks in groupoids (which is a category, via the identity and vertical composition
of strong transformations), and take the morphisms over `S` to be the morphisms of that over
category: a strong transformation together with the commutative triangle against the structure
maps.  Since `h_S` has discrete fibres, the triangle is the same as the pointwise preservation
of structure maps of the English statement; `StackOver.Hom.str_app` and `StackOver.Hom.mk'`
translate between the two forms. The companion `hom.api` module provides the triangle
compatibility lemma. Constructing an over-category morphism uses `CategoryTheory.Over.homMk`,
and its underlying strong transformation is `CategoryTheory.Over.Hom.left`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-! ### The category of stacks in groupoids -/


/-! ### Stacks over `S` as objects of the over category on `h_S` -/






/-! ### The pointwise form of the condition -/


/-- Two morphisms in `Cat` from a fibre of a pseudofunctor to a fibre of the discrete
pseudofunctor of a presheaf of sets are equal when the functors they underlie agree on points
of objects. (Their maps agree because the target fibre is discrete.) -/
lemma catHom_eq_of_pt {C : Type*} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w}
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {T : C} {F₁ F₂ : F.obj (.mk (op T)) ⟶ (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} P).obj (.mk (op T))}
    (h : ∀ x : F.obj (.mk (op T)), pt P (F₁.toFunctor.obj x) = pt P (F₂.toFunctor.obj x)) :
    F₁ = F₂ := by
  ext
  refine CategoryTheory.Functor.ext (F := F₁.toFunctor) (G := F₂.toFunctor)
    (fun x => pt_injective (h x)) (fun X Y f => Subsingleton.elim _ _)



end HodgeAtoms.Stack
