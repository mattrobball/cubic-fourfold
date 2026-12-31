module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullback_associativity
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.pullback_left_unit

/-!
# The quotient stack `[B/A]` of a morphism of abelian sheaves, as a pseudofunctor

For a site `(C, J)` and a morphism `d : A ⟶ B` of sheaves of abelian groups, the fibre of `[B/A]`
over `U` is the groupoid `sliceQuotientObjects J A B d U` of pairs `(P, f)` of a TauCeti torsor
`P` under `A_U` on the slice site `J.over U` and an equivariant map `f : P → B_U`. Restriction
along `g : V ⟶ U` is `GrothendieckTopology.overMapPullback` on the underlying sheaves, and the
identity and composition isomorphisms are `GrothendieckTopology.overMapPullbackId` and
`GrothendieckTopology.overMapPullbackComp`, whose coherence laws are Mathlib's
`overMapPullback_assoc`, `overMapPullback_comp_id` and `overMapPullback_id_comp`.

This restates, on the TauCeti torsors, the pseudofunctor part of the project's old
`abelian_quotient_stack` file (whose torsors were the project's own `SheafTorsor`).
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

section Pullback

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)







end Pullback

/-- The quotient stack `[B/A]` of a morphism `d : A ⟶ B` of sheaves of abelian groups, as a
pseudofunctor `U ↦ [B/A](U)` from `Cᵒᵖ` to categories (with groupoid fibres): restriction
functors `QuotientObject.pullbackFunctor`, identity isomorphisms
`QuotientObject.pullbackIdIso`, composition isomorphisms `QuotientObject.pullbackCompIso`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor"]
def abelianQuotientStack {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) :
    Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat :=
  LocallyDiscrete.mkPseudofunctor
    (fun U => Cat.of (sliceQuotientObjects J A B d U.unop))
    (fun g => (QuotientObject.pullbackFunctor J A B d g.unop).toCatHom)
    (fun U => Cat.Hom.isoMk (QuotientObject.pullbackIdIso J A B d U.unop))
    (fun f g => Cat.Hom.isoMk (QuotientObject.pullbackCompIso J A B d g.unop f.unop))
    (fun f g h => QuotientObject.pullback_associativity J A B d f g h)
    (fun f => QuotientObject.pullback_left_unit J A B d f)
    (fun f => QuotientObject.pullback_right_unit J A B d f)

end HodgeAtoms.Stack
