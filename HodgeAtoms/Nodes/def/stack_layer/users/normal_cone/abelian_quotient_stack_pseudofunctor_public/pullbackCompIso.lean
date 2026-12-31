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



/-- The composition isomorphism `(a ≫ b)^* ≅ b^* ⋙ a^*`, given on the underlying sheaves by the
inverse of `GrothendieckTopology.overMapPullbackComp`. -/
@[blueprint "def.stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.restriction_composition_isomorphism"]
def QuotientObject.pullbackCompIso {U W₀ V : C} (a : V ⟶ W₀) (b : W₀ ⟶ U) :
    QuotientObject.pullbackFunctor J A B d (a ≫ b) ≅
      QuotientObject.pullbackFunctor J A B d b ⋙ QuotientObject.pullbackFunctor J A B d a :=
  NatIso.ofComponents
    (fun x => asIso (X := (QuotientObject.pullbackFunctor J A B d (a ≫ b)).obj x)
      (Y := (QuotientObject.pullbackFunctor J A B d a).obj
        ((QuotientObject.pullbackFunctor J A B d b).obj x))
      { toIso := asIso (X := ((QuotientObject.pullbackFunctor J A B d (a ≫ b)).obj x).torsor)
          (Y := ((QuotientObject.pullbackFunctor J A B d a).obj
            ((QuotientObject.pullbackFunctor J A B d b).obj x)).torsor)
          ⟨(J.overMapPullbackComp (Type w) a b).inv.app x.torsor.sheaf, fun W c p => by
            obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over V) W).surjective c
            have key : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map
                ((Over.mapComp a b).inv.app W.unop).op
                  (Torsor.pullbackGroupEquiv J A (a ≫ b) W
                    (abelianSheafToGrpSheafObjEquiv (A.over V) W c)) =
                Torsor.pullbackGroupEquiv J A b (op ((Over.map a).obj W.unop))
                  (Torsor.pullbackGroupEquiv J A a W
                    (abelianSheafToGrpSheafObjEquiv (A.over V) W c)) := by
              rw [Torsor.pullbackGroupEquiv_apply, Torsor.pullbackGroupEquiv_apply]
              refine (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over U)
                ((Over.mapComp a b).inv.app W.unop).op c).trans ?_
              refine Eq.trans ?_
                (Torsor.pullbackGroupEquiv_apply J A b (op ((Over.map a).obj W.unop)) c).symm
              congr 1
              simp
              rfl
            refine (x.torsor.map_smul ((Over.mapComp a b).inv.app W.unop).op
              (Torsor.pullbackGroupEquiv J A (a ≫ b) W
                (abelianSheafToGrpSheafObjEquiv (A.over V) W c)) p).trans ?_
            rw [key]
            rfl⟩
        compatible := fun W p => by
          refine (x.toB_natural ((Over.mapComp a b).inv.app W) p).symm.trans ?_
          simp
          rfl })
    (fun f => QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext
      ((J.overMapPullbackComp (Type w) a b).inv.naturality f.toIso.hom.hom))))




end Pullback


end HodgeAtoms.Stack
