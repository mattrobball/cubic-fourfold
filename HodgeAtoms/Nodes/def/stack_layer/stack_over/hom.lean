module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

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


@[simp]
lemma StackOver.toOver_hom {S : Scheme.{u}} (𝒳 : StackOver S) :
    (StackOver.toOver 𝒳).hom = 𝒳.toBase :=
  rfl


/-- The underlying morphism of stacks in groupoids of a morphism of stacks over `S`. -/
@[deprecated CategoryTheory.Over.Hom.left]
abbrev StackOver.Hom.hom {S : Scheme.{u}} {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    StackInGroupoids.Hom 𝒳.X 𝒴.X :=
  p.left


/-! ### The pointwise form of the condition -/

/-- Two objects of a discrete fibre of the pseudofunctor of a presheaf of sets with the same
underlying point are equal. -/
lemma pt_injective {C : Type*} [Category.{v} C] {P : Cᵒᵖ ⥤ Type w}
    {T : C} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} P).obj (.mk (op T))}
    (h : pt P M = pt P N) : M = N := by
  obtain ⟨⟨m⟩⟩ := M
  obtain ⟨⟨n⟩⟩ := N
  simp only [pt] at h
  subst h
  rfl




end HodgeAtoms.Stack
