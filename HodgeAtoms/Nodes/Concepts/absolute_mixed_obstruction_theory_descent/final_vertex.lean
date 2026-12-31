module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.edge
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triangle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Bicategory

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Detect the last vertex in the source groupoid by cancelling an edge
after applying a faithful functor to the two triangles. -/
theorem faithfulTriangleCancellation {C E : Type*} [Category* C] [Category* E]
    [IsGroupoid C] [IsGroupoid E] (F : C ⥤ E) [F.Faithful]
    {x₀ x₁ x₂ y₀ y₁ y₂ u₀ u₁ u₂ v₀ v₁ v₂ : C}
    {i : F.obj x₁ ⟶ F.obj x₀} {j : F.obj x₂ ⟶ F.obj y₁} {k : F.obj y₂ ⟶ F.obj y₀}
    {a : y₀ ⟶ x₀} {b : y₁ ⟶ x₁} {c : y₂ ⟶ x₂}
    {I : F.obj u₁ ⟶ F.obj u₀} {J : F.obj u₂ ⟶ F.obj v₁} {K : F.obj v₂ ⟶ F.obj v₀}
    {A : u₀ ⟶ v₀} {B : u₁ ⟶ v₁} {C' : u₂ ⟶ v₂}
    (s₀ : u₀ ⟶ x₀) (s₁ : u₁ ⟶ x₁) (s₂ : u₂ ⟶ x₂)
    (t₀ : v₀ ⟶ y₀) (t₁ : v₁ ⟶ y₁) (t₂ : v₂ ⟶ y₂)
    (tri : inv (F.map c) ≫ k = j ≫ F.map b ≫ i ≫ inv (F.map a))
    (tri' : F.map C' ≫ K = J ≫ inv (F.map B) ≫ I ≫ F.map A)
    (hi : F.map s₁ ≫ i = I ≫ F.map s₀) (hj : F.map s₂ ≫ j = J ≫ F.map t₁)
    (hk : F.map t₂ ≫ k = K ≫ F.map t₀)
    (ha : s₀ = A ≫ t₀ ≫ a) (hb : s₁ = B ≫ t₁ ≫ b) :
    s₂ = C' ≫ t₂ ≫ c := by
  apply F.map_injective
  have h := atlasTripleCancellation (F.map s₀) (F.map s₁) (F.map s₂)
    (F.map t₀) (F.map t₁) (F.map t₂) (b := inv (F.map b))
    (by rw [IsIso.inv_inv]; exact tri) tri' hi hj hk (by simp [ha]) (by simp [hb])
  rw [← cancel_mono (inv (F.map c)), h]
  simp

/-- A faithful atlas detects the last vertex of a torsor triangle when both
the atlas action and the comparison on the overlap satisfy the triangle law. -/
theorem torsorFinalVertex {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap q p act)
    {Q : StackInGroupoids.{u}} (A : StackInGroupoids.Hom X.X Q)
    (hA : ∀ V, (A.app V).toFunctor.Faithful) :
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
    ∀ (c : (act.smul ≫ A : (groupSchemeActionProduct G X).X.toSchPseudofunctor ⟶
        Q.toSchPseudofunctor) ≅ pr ≫ A) (τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase))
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
      let v := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) p
      let w := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) p
      let z := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) p
      let d := whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso hmq)
      let e := whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso hbq)
      let g := whiskerLeftIso (B := SchPseudofunctor.{u}) τ (eqToIso act.mul_smul)
      src i r ei = v ≪≫ src k m ek ≪≫ d →
      tgt i r ei = w ≪≫ src j t ej ≪≫ e →
      (∀ V x,
        let F := (A.app V).toFunctor
        let α := fun f : StackInGroupoids.Hom (tripDom (G := G) X.toBase)
            (groupSchemeActionProduct G X).X =>
          cellAt c.hom V (((τ.vcomp f).app V).toFunctor.obj x)
        let β := fun l : StackInGroupoids.Hom D R =>
          F.map (cellAt O.afterAction.hom V ((l.app V).toFunctor.obj x)) ≫
          cellAt c.hom V (((l.vcomp O.transition).app V).toFunctor.obj x) ≫
          F.map (cellAt O.before.inv V ((l.app V).toFunctor.obj x))
        inv (F.map (cellAt g.hom V x)) ≫ α m =
          α t ≫ F.map (cellAt e.hom V x) ≫ α r ≫ inv (F.map (cellAt d.hom V x)) ∧
        F.map (cellAt z.hom V x) ≫ β k =
          β j ≫ inv (F.map (cellAt w.hom V x)) ≫ β i ≫ F.map (cellAt v.hom V x)) →
      tgt j t ej = z ≪≫ tgt k m ek ≪≫ g := by
  intro R a b pr r m t hmq hbq D _ i j k h₀ h₁ h₂ c τ ei ej ek src tgt v w z d e g hs ht htri
  apply Iso.ext
  refine Pseudofunctor.StrongTrans.homCategory.ext fun V => Cat.Hom₂.ext ?_
  refine NatTrans.ext (funext fun x => ?_)
  let := hA V
  obtain ⟨h, h'⟩ := htri V x
  have hi := actionEdgeTransport a b p O.transition pr act.smul A c O.before O.afterAction i τ r ei V x
  have hj := actionEdgeTransport a b p O.transition pr act.smul A c O.before O.afterAction j τ t ej V x
  have hk := actionEdgeTransport a b p O.transition pr act.smul A c O.before O.afterAction k τ m ek V x
  refine faithfulTriangleCancellation (A.app V).toFunctor
    (cellAt (src i r ei).hom V x) (cellAt (tgt i r ei).hom V x) (cellAt (tgt j t ej).hom V x)
    (cellAt (src k m ek).hom V x) (cellAt (src j t ej).hom V x) (cellAt (tgt k m ek).hom V x)
    h h' ?_ ?_ ?_ ?_ ?_
  · simp only [Category.assoc]
    exact hi
  · simp only [Category.assoc]
    exact hj
  · simp only [Category.assoc]
    exact hk
  · exact congrArg (fun r => cellAt r.hom V x) hs
  · exact congrArg (fun r => cellAt r.hom V x) ht

end HodgeAtoms.Stack
