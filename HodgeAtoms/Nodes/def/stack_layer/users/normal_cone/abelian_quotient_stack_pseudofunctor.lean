module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_2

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

/-- The restriction functor `g^* : [B/A](U) ⥤ [B/A](V)`; on an isomorphism `u` it is
`J.overMapPullback _ g` applied to the underlying morphism of sheaves of `u`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.restriction_functor"]
def QuotientObject.pullbackFunctor {U V : C} (g : V ⟶ U) :
    sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A B d V where
  obj := QuotientObject.pullback J A B d g
  map {x y} f :=
    { toIso := asIso (X := (QuotientObject.pullback J A B d g x).torsor)
        (Y := (QuotientObject.pullback J A B d g y).torsor)
        ⟨(J.overMapPullback (Type w) g).map f.toIso.hom.hom, fun W a p =>
          f.toIso.hom.map_smul (op ((Over.map g).obj W.unop))
            (Torsor.pullbackGroupEquiv J A g W a) p⟩
      compatible W p := f.compatible ((Over.map g).obj W) p }
  map_id x := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    ((J.overMapPullback (Type w) g).map_id x.torsor.sheaf)))
  map_comp f h := QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
    ((J.overMapPullback (Type w) g).map_comp f.toIso.hom.hom h.toIso.hom.hom)))






end Pullback


end HodgeAtoms.Stack
