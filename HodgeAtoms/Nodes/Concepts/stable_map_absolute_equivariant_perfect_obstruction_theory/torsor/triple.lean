module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Bicategory

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On a composable triple of the kernel pair the three transitions
come from one action triple. The identifications of each common vertex
agree, including the action associativity at the final vertex. -/
def dmTorsorActionTriple {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap q p act) : Prop :=
  let R := twoFibreProductStack q q
  let a := TauCeti.Stack.twoFiberProduct.fst.{u + 1,u} q q
  let b := TauCeti.Stack.twoFiberProduct.snd.{u + 1,u} q q
  let pr := groupSchemeActionProjectionPseudofunctor G X
  let r := act.faceDrop
  let m := act.mulWhisker
  let t := act.assoc.vcomp act.actWhisker
  let hmq := act.mulWhisker_snd.trans act.faceDrop_snd.symm
  let hbq := equivariantLinearization_hbq S G act
  ∀ (D : StackInGroupoids.{u}) (_ : IsDeligneMumford D)
    (i j k : StackInGroupoids.Hom D R)
    (h₀ : i.vcomp a = k.vcomp a) (h₁ : i.vcomp b = j.vcomp a) (h₂ : j.vcomp b = k.vcomp b),
    let cell (l : StackInGroupoids.Hom D R) :=
      (associator (B := SchPseudofunctor.{u}) l a q) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) l (twoFibreProductComm q q) ≪≫ (associator (B := SchPseudofunctor.{u}) l b q).symm
    cell i ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) q ≪≫ cell j ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) q =
      whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) q ≪≫ cell k →
    ∃ (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
      (ei : (i ≫ O.transition : D.toSchPseudofunctor ⟶
        (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ r)
      (ej : (j ≫ O.transition : D.toSchPseudofunctor ⟶
        (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ t)
      (ek : (k ≫ O.transition : D.toSchPseudofunctor ⟶
        (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ m),
      let src (l : StackInGroupoids.Hom D R)
          (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X)
          (e : (l ≫ O.transition : D.toSchPseudofunctor ⟶
            (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ f) :=
        associator (B := SchPseudofunctor.{u}) l a p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) l O.before ≪≫
        (associator (B := SchPseudofunctor.{u}) l O.transition pr).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) e pr ≪≫ associator (B := SchPseudofunctor.{u}) τ f pr
      let tgt (l : StackInGroupoids.Hom D R)
          (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X)
          (e : (l ≫ O.transition : D.toSchPseudofunctor ⟶
            (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ f) :=
        associator (B := SchPseudofunctor.{u}) l b p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) l O.afterAction ≪≫
        (associator (B := SchPseudofunctor.{u}) l O.transition act.smul).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) e act.smul ≪≫
        associator (B := SchPseudofunctor.{u}) τ f act.smul
      src i r ei = whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) p ≪≫ src k m ek ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso hmq) ∧
      tgt i r ei = whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) p ≪≫ src j t ej ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso hbq) ∧
      tgt j t ej = whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) p ≪≫ tgt k m ek ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso act.mul_smul)

end HodgeAtoms
