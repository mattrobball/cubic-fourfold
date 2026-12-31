module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientHom

/-!
# The quotient stack `[B/A]` of a homomorphism of abelian sheaves

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, the fibre of
`[B/A]` over `U` is the groupoid of pairs `(P, f)` of an `A_U`-torsor `P` on the slice site
`J.over U` and an `A_U`-equivariant map `f : P ⟶ B_U`. Restriction along `g : V ⟶ U` is
`GrothendieckTopology.overMapPullback` on carriers, and the identity and composition
isomorphisms are `GrothendieckTopology.overMapPullbackId` and
`GrothendieckTopology.overMapPullbackComp`, as in `GrothendieckTopology.pseudofunctorOver`.
-/

@[expose] public section

universe v u
open CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false



namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A : Sheaf J AddCommGrpCat.{max u v}}









end CategoryTheory.Sheaf.Torsor


/- The quotient objects and all groupoid and restriction operations come from the stack layer.
These aliases name its declarations and allow the additive torsor lemmas above to keep their
existing import path. -/
export HodgeAtoms.Stack (QuotientObject QuotientIso QuotientHom quotientCategory quotientGroupoid
  sliceQuotientObjects abelianQuotientStack)

namespace QuotientObject

export HodgeAtoms.Stack.QuotientObject (pullback pullbackFunctor pullbackIdIso pullbackCompIso
  pullback_associativity pullback_left_unit pullback_right_unit)

end QuotientObject

namespace SheafTorsor

export HodgeAtoms.Stack.Torsor (pullback)

end SheafTorsor


end
