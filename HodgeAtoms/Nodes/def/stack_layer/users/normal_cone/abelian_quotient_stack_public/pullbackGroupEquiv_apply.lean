module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullbackGroupEquiv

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


/-- The identification `Torsor.pullbackGroupEquiv` sends the element `a` of `A(W)`, as a section
of the group sheaf of `A_V`, to the same element as a section of the group sheaf of `A_U`. -/
@[simp]
theorem Torsor.pullbackGroupEquiv_apply {U V : C} (g : V ⟶ U) (W : (Over V)ᵒᵖ)
    (a : Multiplicative ((A.over V).obj.obj W)) :
    Torsor.pullbackGroupEquiv J A g W (abelianSheafToGrpSheafObjEquiv (A.over V) W a) =
      abelianSheafToGrpSheafObjEquiv (A.over U) (op ((Over.map g).obj W.unop)) a := by
  change abelianSheafToGrpSheafObjEquiv (A.over U) (op ((Over.map g).obj W.unop))
    ((abelianSheafToGrpSheafObjEquiv (A.over V) W).symm
      (abelianSheafToGrpSheafObjEquiv (A.over V) W a)) = _
  rw [MulEquiv.symm_apply_apply]




end Pullback

end HodgeAtoms.Stack
