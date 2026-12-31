module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A map between two stacks over a base, 2-Cartesian over a map `g` and matching two closed
substacks, can be carried along equalities of the two stacks with their projections and closed
substacks. -/
theorem exists_matching_map_of_heq {S : Scheme.{0}} {X X' T₁ T₂ T₁' T₂' : StackOver S}
    (g : StackOver.Hom X' X)
    (q₁ : StackOver.Hom T₁ X) (q₂ : StackOver.Hom T₂ X)
    (q₁' : StackOver.Hom T₁' X') (q₂' : StackOver.Hom T₂' X')
    (C₁ : ClosedSubstack T₁.X) (C₂ : ClosedSubstack T₂.X)
    (C₁' : ClosedSubstack T₁'.X) (C₂' : ClosedSubstack T₂'.X)
    (hT : T₁ = T₂) (hT' : T₁' = T₂') (hq : HEq q₁ q₂) (hq' : HEq q₁' q₂')
    (hC : HEq C₁ C₂) (hC' : HEq C₁' C₂') (k : StackOver.Hom T₁' T₁)
    (cartesian : IsTwoCartesian k.left q₁'.left q₁.left g.left)
    (cone : C₁' = C₁.inverseImage k.left) :
    ∃ k₂ : StackOver.Hom T₂' T₂,
      IsTwoCartesian k₂.left q₂'.left q₂.left g.left ∧ C₂' = C₂.inverseImage k₂.left := by
  subst hT
  subst hT'
  cases hq
  cases hq'
  cases hC
  cases hC'
  exact ⟨k, cartesian, cone⟩

/-- The inverse image of a closed substack along a map out of a stack over a base does not
change, up to heterogeneous equality, when the source is replaced by an equal one. -/
theorem heq_inverseImage_eqRec {S : Scheme.{0}} {T₁ T₂ A : StackOver S} (hT : T₁ = T₂)
    (q : StackOver.Hom T₁ A) (Z : ClosedSubstack A.X) :
    HEq (Z.inverseImage (hT ▸ q).left) (Z.inverseImage q.left) := by
  subst hT
  rfl

/-- A morphism over a base whose transport along an equality of its source is `q₂` corresponds
to `q₂`. -/
theorem heq_of_eqRec_hom_eq {S : Scheme.{0}} {T₁ T₂ X : StackOver S} (hT : T₁ = T₂)
    (q₁ : StackOver.Hom T₁ X) (q₂ : StackOver.Hom T₂ X)
    (h : (hT ▸ q₁ : StackOver.Hom T₂ X) = q₂) : HEq q₁ q₂ := by
  subst hT
  exact heq_of_eq h

end HodgeAtoms.Stack
