module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullbackGroupEquiv_apply

/-!
# The data of the quotient stack `[B/A]` of a morphism of abelian sheaves

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, an object of `[B/A]`
is a torsor `P` under `A` (a `CategoryTheory.Sheaf.Torsor` under the sheaf of groups underlying
`A`, `CategoryTheory.abelianSheafToGrpSheaf`) together with a natural map `f : P → B` of sheaves
of sets with `f (a • p) = d a + f p`. Morphisms are isomorphisms of torsors commuting with the maps
to `B`. Over an object `U` the objects live on the slice site `J.over U`; restriction along
`g : V ⟶ U` is `GrothendieckTopology.overMapPullback` on the underlying sheaves.

This restates, on the TauCeti torsors, the data of the project's old
`abelian_quotient_stack` file (whose torsors were the project's own `SheafTorsor`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack







section Pullback

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)



/-- The restriction `g^* P` of an `A_U`-torsor along `g : V ⟶ U`: the sheaf is
`J.overMapPullback _ g` of `P`, with the action restricted along `Over.map g`.
This is TauCeti's restriction of torsors to slices,
`Sheaf.Torsor.overMapPullback`, at the sheaf of groups underlying `A`
(the group sheaves `(abelianSheafToGrpSheaf _).obj (A.over _)` below are
definitionally `((abelianSheafToGrpSheaf J).obj A).over _`). -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack.torsor_restriction"]
def Torsor.pullback {U V : C} (g : V ⟶ U)
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))) :
    Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over V)).obj (A.over V)) :=
  (Sheaf.Torsor.overMapPullback (G := (abelianSheafToGrpSheaf J).obj A) g).obj P



end Pullback

end HodgeAtoms.Stack
