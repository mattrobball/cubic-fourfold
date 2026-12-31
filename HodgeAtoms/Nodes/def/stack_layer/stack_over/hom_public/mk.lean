module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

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




/-- Construct a morphism of stacks over `S` from an underlying morphism of stacks in groupoids
and the pointwise preservation of structure maps.

Let S be a scheme and X, Y stacks over S. A morphism from X to Y over S consists of
- a morphism of the underlying stacks in groupoids f : X → Y (a strong transformation of the
  underlying pseudofunctors), and
- the condition that f preserves structure maps: for every scheme T and every object x of the fibre
  of X over T, the structure map T → S of f_T(x) equals the structure map T → S of x.
-/
def StackOver.Hom.mk' {S : Scheme.{u}} {𝒳 𝒴 : StackOver S}
    (f : StackInGroupoids.Hom 𝒳.X 𝒴.X)
    (h : ∀ (T : Scheme.{u}) (x : 𝒳.X.toSchPseudofunctor.obj (.mk (op T))),
      𝒴.str ((f.app (.mk (op T))).toFunctor.obj x) = 𝒳.str x) :
    StackOver.Hom 𝒳 𝒴 :=
  Over.homMk f (by
    simp only [StackOver.toOver, Over.mk_hom]
    apply strongTrans_eq_of_pt
    intro T x
    exact h T x)

end HodgeAtoms.Stack
