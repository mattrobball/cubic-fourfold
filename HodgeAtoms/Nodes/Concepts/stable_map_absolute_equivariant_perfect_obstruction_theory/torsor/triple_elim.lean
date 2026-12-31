module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
/-- Eliminate the lifted triple using the three explicit comparison cells. -/
theorem dmTorsorActionTriple_elim {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{u}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hO : dmTorsorActionTriple c p act O)
    (D : StackInGroupoids.{u}) (hD : IsDeligneMumford D)
      (i j k : StackInGroupoids.Hom D (twoFibreProductStack c c))
      (h₀ : i.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} c c) =
        k.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} c c))
      (h₁ : i.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} c c) =
        j.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} c c))
      (h₂ : j.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} c c) =
        k.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} c c)) :
      let cell (l : StackInGroupoids.Hom D (twoFibreProductStack c c)) :=
        (associator (B := SchPseudofunctor.{u}) l (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} c c) c) ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{u}) l (twoFibreProductComm c c) ≪≫
        (associator (B := SchPseudofunctor.{u}) l (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} c c) c).symm
      cell i ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) c ≪≫ cell j ≪≫
          whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) c =
        whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) c ≪≫ cell k →
      ∀ {goal : Prop}, (∀ (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
    (ei : (i ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.faceDrop)
    (ej : (j ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅
        τ ≫ (act.assoc.vcomp act.actWhisker))
    (ek : (k ≫ O.transition : D.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G X).X.toSchPseudofunctor) ≅ τ ≫ act.mulWhisker) 
    (_h1 : (associator (B := SchPseudofunctor.{u}) i (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) i O.before ≪≫ (associator (B := SchPseudofunctor.{u}) i O.transition (groupSchemeActionProjectionPseudofunctor G X)).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) ei (groupSchemeActionProjectionPseudofunctor G X) ≪≫ associator (B := SchPseudofunctor.{u}) τ act.faceDrop (groupSchemeActionProjectionPseudofunctor G X)) =
      whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) p ≪≫ (associator (B := SchPseudofunctor.{u}) k (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) k O.before ≪≫ (associator (B := SchPseudofunctor.{u}) k O.transition (groupSchemeActionProjectionPseudofunctor G X)).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) ek (groupSchemeActionProjectionPseudofunctor G X) ≪≫ associator (B := SchPseudofunctor.{u}) τ act.mulWhisker (groupSchemeActionProjectionPseudofunctor G X)) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso (act.mulWhisker_snd.trans act.faceDrop_snd.symm)))
    (_h2 : (associator (B := SchPseudofunctor.{u}) i (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) i O.afterAction ≪≫ (associator (B := SchPseudofunctor.{u}) i O.transition act.smul).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) ei act.smul ≪≫ associator (B := SchPseudofunctor.{u}) τ act.faceDrop act.smul) =
      whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) p ≪≫ (associator (B := SchPseudofunctor.{u}) j (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) j O.before ≪≫ (associator (B := SchPseudofunctor.{u}) j O.transition (groupSchemeActionProjectionPseudofunctor G X)).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) ej (groupSchemeActionProjectionPseudofunctor G X) ≪≫ associator (B := SchPseudofunctor.{u}) τ (act.assoc.vcomp act.actWhisker) (groupSchemeActionProjectionPseudofunctor G X)) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso (equivariantLinearization_hbq S G act)))
    (_h3 : (associator (B := SchPseudofunctor.{u}) j (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) j O.afterAction ≪≫ (associator (B := SchPseudofunctor.{u}) j O.transition act.smul).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) ej act.smul ≪≫ associator (B := SchPseudofunctor.{u}) τ (act.assoc.vcomp act.actWhisker) act.smul) =
      whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) p ≪≫ (associator (B := SchPseudofunctor.{u}) k (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} c c) p ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) k O.afterAction ≪≫ (associator (B := SchPseudofunctor.{u}) k O.transition act.smul).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) ek act.smul ≪≫ associator (B := SchPseudofunctor.{u}) τ act.mulWhisker act.smul) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso act.mul_smul))
      , goal) → goal := by
  intro cell hc goal H
  have h := (dmTorsorActionTriple_iff c p act O).mp hO D hD i j k h₀ h₁ h₂ hc
  exact h.elim fun τ e => e.elim fun ei b => b.elim fun ej w => w.elim fun ek t =>
    H τ ei ej ek t.1 t.2.1 t.2.2
end HodgeAtoms
