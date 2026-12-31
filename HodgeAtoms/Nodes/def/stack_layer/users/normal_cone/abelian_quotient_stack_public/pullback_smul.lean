module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback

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




/-- Restricted along `g`, an element `a` of `A(W)` acts on the sections of `g^* P` over `W` as it
acts on the sections of `P` over `W` viewed over `U`. -/
theorem Torsor.pullback_smul {U V : C} (g : V ⟶ U)
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))) (W : Over V)
    (a : A.obj.obj (op W.left)) (p : P.sheaf.obj.obj (op ((Over.map g).obj W))) :
    @HSMul.hSMul _ ((Torsor.pullback J A g P).sheaf.obj.obj (op W)) _ instHSMul
      (abelianSheafToGrpSheafObjEquiv (A.over V) (op W) (Multiplicative.ofAdd a)) p =
      abelianSheafToGrpSheafObjEquiv (A.over U) (op ((Over.map g).obj W))
        (Multiplicative.ofAdd a) • p := by
  change Torsor.pullbackGroupEquiv J A g (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over V) (op W) (Multiplicative.ofAdd a)) • p = _
  rw [Torsor.pullbackGroupEquiv_apply]
  rfl


end Pullback

end HodgeAtoms.Stack
