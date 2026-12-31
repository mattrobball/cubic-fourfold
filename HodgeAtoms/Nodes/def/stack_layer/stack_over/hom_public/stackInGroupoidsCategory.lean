module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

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

/-- Stacks in groupoids on schemes of a universe form a category: morphisms are the strong
transformations `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom`, composition is their vertical
composition, and identities are the identity strong transformations.  (The laws hold because
`Cat` is a strict bicategory: the naturality isomorphisms of a composite against the identity or
an associate agree componentwise, and the fibres it is evaluated in are where `Cat`'s structural
isomorphisms act by identities.) -/
noncomputable instance stackInGroupoidsCategory : Category (StackInGroupoids.{u}) where
  Hom X Y := StackInGroupoids.Hom X Y
  id X := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  comp f g := Pseudofunctor.StrongTrans.vcomp f g
  id_comp f := by
    cases f with | mk app nat nn ni nc =>
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
      Pseudofunctor.StrongTrans.id]
    congr 1
    funext a b f
    apply Iso.ext
    ext X
    simp
  comp_id f := by
    cases f with | mk app nat nn ni nc =>
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax,
      Pseudofunctor.StrongTrans.id]
    congr 1
    funext a b f
    apply Iso.ext
    ext X
    simp
  assoc f g h := by
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    apply Iso.ext
    ext X
    simp

/-! ### Stacks over `S` as objects of the over category on `h_S` -/






/-! ### The pointwise form of the condition -/





end HodgeAtoms.Stack
