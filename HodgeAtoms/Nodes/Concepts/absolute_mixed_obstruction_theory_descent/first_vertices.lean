module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Bicategory

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Lift a prescribed source comparison across the action product, with
arbitrary invertible changes of bracketing on both ends. -/
theorem actionFaceIsoWithSource {S : Scheme.{u}} {G : Over S} {X : StackOver S}
    {D : StackInGroupoids.{u}} {l r : StackInGroupoids.Hom D (groupSchemeActionProduct G X).X}
    {a b : StackInGroupoids.Hom D X.X}
    (h : l.vcomp (actFst X.toBase) = r.vcomp (actFst X.toBase))
    (L : Cell(D, X.X; a, l.vcomp (groupSchemeActionProjectionPseudofunctor G X)))
    (R : Cell(D, X.X; r.vcomp (groupSchemeActionProjectionPseudofunctor G X), b))
    (e : Cell(D, X.X; a, b)) :
    ∃ j : Cell(D, (groupSchemeActionProduct G X).X; l, r), L ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) j
      (groupSchemeActionProjectionPseudofunctor G X) ≪≫ R = e := by
  let c := L.symm ≪≫ e ≪≫ R.symm
  refine ⟨twoFibreProductHomIso (groupToBase (G := G)) X.toBase (eqToIso h) c, ?_⟩
  have w := twoFibreProductHomIso_whiskerRight_snd (groupToBase (G := G)) X.toBase
    (φ₁ := l) (φ₂ := r) (eqToIso h) c
  erw [w]
  simp [c]

/-- Choose the three face comparisons so the initial and middle vertices
agree. Only the final vertex requires the action cocycle. -/
theorem torsorTripleFirstVertices {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap q p act) :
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
    (h₀ : i.vcomp a = k.vcomp a) (h₁ : i.vcomp b = j.vcomp a),
    ∀ (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase)),
      (i.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp r).vcomp (actFst X.toBase) →
      (j.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp t).vcomp (actFst X.toBase) →
      (k.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp m).vcomp (actFst X.toBase) →
      ((i.vcomp a).vcomp p) = τ.vcomp (r.vcomp pr) →
    ∃ (ei : (i ≫ O.transition : D.toSchPseudofunctor ⟶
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
      tgt i r ei = whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) p ≪≫ src j t ej ≪≫ whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso hbq) := by
  intro R a b pr r m t hmq hbq D _ i j k h₀ h₁ τ hi hj hk he
  let L (l : StackInGroupoids.Hom D R) :=
    associator (B := SchPseudofunctor.{u}) l a p ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) l O.before ≪≫
      (associator (B := SchPseudofunctor.{u}) l O.transition pr).symm
  let U (f : StackInGroupoids.Hom (tripDom (G := G) X.toBase) (groupSchemeActionProduct G X).X) :=
    associator (B := SchPseudofunctor.{u}) τ f pr
  obtain ⟨ei, hei⟩ := actionFaceIsoWithSource (X := X) hi (L i) (U r) (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ he)
  let y := associator (B := SchPseudofunctor.{u}) i b p ≪≫
    whiskerLeftIso (B := SchPseudofunctor.{u}) i O.afterAction ≪≫
    (associator (B := SchPseudofunctor.{u}) i O.transition act.smul).symm ≪≫
    whiskerRightIso (B := SchPseudofunctor.{u}) ei act.smul ≪≫
    associator (B := SchPseudofunctor.{u}) τ r act.smul
  let v := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) p
  let w := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) p
  let z := whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso hmq)
  let d := whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso hbq)
  obtain ⟨ej, hej⟩ := actionFaceIsoWithSource (X := X) hj (L j) (U t) (w.symm ≪≫ y ≪≫ d.symm)
  obtain ⟨ek, hek⟩ := actionFaceIsoWithSource (X := X) hk (L k) (U m) (v.symm ≪≫ @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ he ≪≫ z.symm)
  refine ⟨ei, ej, ek, ?_, ?_⟩
  · simp only [L, U, Iso.trans_assoc] at hei hek
    dsimp only
    rw [hei, hek]
    simp [v, z]
  · simp only [L, U, Iso.trans_assoc] at hej
    dsimp only
    rw [hej]
    simp [w, y, d]

end HodgeAtoms.Stack
