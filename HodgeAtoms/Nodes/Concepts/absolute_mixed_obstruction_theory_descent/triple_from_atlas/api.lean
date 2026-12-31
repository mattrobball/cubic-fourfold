module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.edge
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.first_vertices
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.final_vertex
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.kernel_triangle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Bicategory

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A marked atlas with a multiplicative action cell gives all three
vertex equations for a torsor overlap admitting the indicated group coordinates. -/
theorem dmTorsorActionTriple_of_atlas {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap q p act)
    {Q : StackInGroupoids.{u}} (A : StackInGroupoids.Hom X.X Q)
    (B : StackInGroupoids.Hom Z Q)
    (sq : (q ≫ B : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ A)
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
  let δ : (a ≫ q : R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) ≅ b ≫ q := twoFibreProductComm q q
  ∀ (c : (act.smul ≫ A : (groupSchemeActionProduct G X).X.toSchPseudofunctor ⟶
        Q.toSchPseudofunctor) ≅ pr ≫ A),
    (∀ V y,
      let F := (A.app V).toFunctor
      F.map (cellAt O.afterAction.hom V y) ≫
        cellAt c.hom V ((O.transition.app V).toFunctor.obj y) ≫
        F.map (cellAt O.before.inv V y) =
      cellAt sq.inv V ((b.app V).toFunctor.obj y) ≫
        (B.app V).toFunctor.map (cellAt δ.inv V y) ≫
        cellAt sq.hom V ((a.app V).toFunctor.obj y)) →
    (∀ V (y : (tripDom (G := G) X.toBase).toSchPseudofunctor.obj V),
      let F := (A.app V).toFunctor
      let α := fun f : StackInGroupoids.Hom (tripDom (G := G) X.toBase)
          (groupSchemeActionProduct G X).X => cellAt c.hom V ((f.app V).toFunctor.obj y)
      let d := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (tripDom (G := G) X.toBase).toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ hmq
      let e := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (tripDom (G := G) X.toBase).toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ hbq
      let g := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (tripDom (G := G) X.toBase).toSchPseudofunctor) (G := X.X.toSchPseudofunctor)) _ _ act.mul_smul
      inv (F.map (cellAt g.hom V y)) ≫ α m =
        α t ≫ F.map (cellAt e.hom V y) ≫ α r ≫ inv (F.map (cellAt d.hom V y))) →
    (∀ (D : StackInGroupoids.{u}) (i j k : StackInGroupoids.Hom D R),
      i.vcomp a = k.vcomp a → i.vcomp b = j.vcomp a → j.vcomp b = k.vcomp b →
      ∃ τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase),
        (i.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp r).vcomp (actFst X.toBase) ∧
        (j.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp t).vcomp (actFst X.toBase) ∧
        (k.vcomp O.transition).vcomp (actFst X.toBase) = (τ.vcomp m).vcomp (actFst X.toBase) ∧
        ((i.vcomp a).vcomp p) = τ.vcomp (r.vcomp pr)) →
    dmTorsorActionTriple q p act O := by
  intro R a b pr r m t hmq hbq δ c route mul coords
  unfold dmTorsorActionTriple
  intro _ _ _ _ _ _ _ _ _ D hD i j k h₀ h₁ h₂ cell hc
  obtain ⟨τ, hi, hj, hk, hp⟩ := coords D i j k h₀ h₁ h₂
  obtain ⟨ei, ej, ek, hs, ht⟩ := torsorTripleFirstVertices q p act O D hD i j k h₀ h₁ τ hi hj hk hp
  refine ⟨τ, ei, ej, ek, hs, ht, ?_⟩
  apply torsorFinalVertex q p act O A hA D hD i j k h₀ h₁ h₂ c τ ei ej ek hs ht
  intro V x F α β
  refine ⟨mul V ((τ.app V).toFunctor.obj x), ?_⟩
  have hh := kernelAtlasTriangle q p B A sq δ D i j k h₀ h₁ h₂ hc V x
  dsimp only [β, F]
  dsimp only at route
  erw [route V ((k.app V).toFunctor.obj x), route V ((j.app V).toFunctor.obj x),
    route V ((i.app V).toFunctor.obj x)]
  exact hh

end HodgeAtoms.Stack
