module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import Mathlib.CategoryTheory.Comma.Over.Basic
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





/-- Every morphism of stacks over `S` preserves structure maps: for a scheme `T` and an object
`x` of the fibre of `𝒳` over `T`, the structure map of `p_T(x)` is that of `x`. This is the
triangle of the over category, evaluated in the discrete fibre `h_S(T)`. -/
lemma StackOver.Hom.str_app {S : Scheme.{u}} {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴)
    (T : Scheme.{u}) (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))) :
    𝒴.str ((p.left.app (.mk (op T))).toFunctor.obj x) = 𝒳.str x := by
  have h : p.left ≫ (StackOver.toOver 𝒴).hom = (StackOver.toOver 𝒳).hom := Over.w p
  exact congrArg (pt (yoneda.obj S))
    (congrArg (fun F => F.toFunctor.obj x)
      (congrArg (fun η => η.app (.mk (op T))) h))

/-! ### The pointwise form of the condition -/





end HodgeAtoms.Stack
