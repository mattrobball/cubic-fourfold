module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor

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


/-- The identity isomorphism `(𝟙 U)^* ≅ 𝟭`, given on the underlying sheaves by
`GrothendieckTopology.overMapPullbackId`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.restriction_identity_isomorphism"]
def QuotientObject.pullbackIdIso (U : C) :
    QuotientObject.pullbackFunctor J A B d (𝟙 U) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun x => asIso (X := (QuotientObject.pullbackFunctor J A B d (𝟙 U)).obj x) (Y := x)
      { toIso := asIso (X := ((QuotientObject.pullbackFunctor J A B d (𝟙 U)).obj x).torsor)
          (Y := x.torsor)
          ⟨(J.overMapPullbackId (Type w) U).hom.app x.torsor.sheaf, fun W a p => by
            obtain ⟨b, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) W).surjective a
            refine (x.torsor.map_smul ((Over.mapId U).inv.app W.unop).op
              (Torsor.pullbackGroupEquiv J A (𝟙 U) W
                (abelianSheafToGrpSheafObjEquiv (A.over U) W b)) p).trans ?_
            congr 1
            rw [Torsor.pullbackGroupEquiv_apply]
            refine (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over U)
              ((Over.mapId U).inv.app W.unop).op b).trans ?_
            congr 1
            simp
            rfl⟩
        compatible := fun W p => by
          refine (x.toB_natural ((Over.mapId U).inv.app W) p).symm.trans ?_
          simp
          rfl })
    (fun f => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
      ((J.overMapPullbackId (Type w) U).hom.naturality f.toIso.hom.hom))))





end Pullback


end HodgeAtoms.Stack
