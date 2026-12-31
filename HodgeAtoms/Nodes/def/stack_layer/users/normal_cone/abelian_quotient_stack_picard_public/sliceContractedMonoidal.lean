module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product_public.sliceMonoidalContractedProduct

/-!
# `[B/A]` is a strictly commutative Picard stack

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, the quotient stack
`abelianQuotientStack J A B d` (objects: TauCeti torsors `P` under `A` with an equivariant map
`f : P → B`) is a stack for `J`; its fibres are strictly commutative Picard groupoids whose tensor
product is the contracted product of torsors (the sheaf quotient of `P × P'` by the antidiagonal
`A`-action), and the restriction functors are monoidal; its restriction to a slice site is the
quotient stack of the restricted sheaves; and the trivial objects `τ_b` satisfy
`τ_b ≅ τ_{b'} ↔ b - b' ∈ d(A(U))`, `Aut τ_b ≅ ker d`, and every object is locally trivial.

This restates, on TauCeti's `Sheaf.Torsor` and for sheaves of abelian groups in any universe `w`,
the project's old `abelian_quotient_stack_picard` (there on the project's own `SheafTorsor`, with
sheaves in universe `max u v`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The contracted-product monoidal structure on `[B/A](U)`: the concrete
`contractedProductMonoidal` construction specialized to the slice site
`J.over U`, the restricted sheaves `A.over U` and `B.over U`, and the restricted
morphism. The contracted-product laws for this data are
`contractedProductSliceLaws`. -/
noncomputable abbrev sliceContractedMonoidal (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)] :
    MonoidalCategory (sliceQuotientObjects J A B d U) :=
  contractedProductMonoidal (J.over U) (A.over U) (B.over U)
    ((J.overPullback AddCommGrpCat U).map d)






section SliceRestriction


















end SliceRestriction




end HodgeAtoms.Stack
