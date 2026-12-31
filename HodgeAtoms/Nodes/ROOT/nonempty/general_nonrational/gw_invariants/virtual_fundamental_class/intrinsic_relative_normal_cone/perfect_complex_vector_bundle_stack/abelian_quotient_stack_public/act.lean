module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.exports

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

/-- Write the library action of the underlying group sheaf in additive notation. -/
abbrev act (P : Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A))
    (X : C) (a : A.obj.obj (op X)) (p : P.sheaf.obj.obj (op X)) :=
  CategoryTheory.abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • p








end CategoryTheory.Sheaf.Torsor


/- The quotient objects and all groupoid and restriction operations come from the stack layer.
These aliases name its declarations and allow the additive torsor lemmas above to keep their
existing import path. -/

namespace QuotientObject


end QuotientObject

namespace SheafTorsor


end SheafTorsor


end
