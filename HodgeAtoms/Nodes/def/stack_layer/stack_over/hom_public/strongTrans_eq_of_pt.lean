module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.catHom_eq_of_pt
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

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



/-- Let C be a category and P a presheaf of sets on C. Two strong transformations of a
pseudofunctor F : LocallyDiscrete Cᵒᵖ → Cat into the discrete pseudofunctor of P are equal when,
over every object T of C, they send every object of the source fibre F(.mk (op T)) to objects
with the same underlying point in P(T). The fibres of the target are discrete, so the
components of the naturality isomorphisms are forced and only the components on objects matter. -/
@[blueprint "HodgeAtoms.Stack.strongTrans_eq_of_pt"]
lemma strongTrans_eq_of_pt {C : Type*} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w}
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {η θ : F ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} P}
    (h : ∀ (T : C) (x : F.obj (.mk (op T))),
      pt P ((η.app (.mk (op T))).toFunctor.obj x) = pt P ((θ.app (.mk (op T))).toFunctor.obj x)) :
    η = θ := by
  cases η with | mk app₁ nat₁ _ _ _ =>
  cases θ with | mk app₂ nat₂ _ _ _ =>
  have happ : app₁ = app₂ := by
    funext ⟨⟨T⟩⟩
    exact catHom_eq_of_pt (h T)
  subst happ
  congr 1
  funext a ⟨⟨T⟩⟩ f
  apply Iso.ext
  ext X
  exact Subsingleton.elim _ _


end HodgeAtoms.Stack
