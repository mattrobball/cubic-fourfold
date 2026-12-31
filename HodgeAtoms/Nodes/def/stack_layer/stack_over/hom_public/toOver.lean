module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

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

/-- A stack over `S` as an object of the over category on `h_S` among stacks in groupoids: its
underlying stack together with its structure morphism, as an arrow into `h_S`. -/
def StackOver.toOver {S : Scheme.{u}} (𝒳 : StackOver S) : Over (schemeStack S) :=
  Over.mk 𝒳.toBase





/-! ### The pointwise form of the condition -/





end HodgeAtoms.Stack
