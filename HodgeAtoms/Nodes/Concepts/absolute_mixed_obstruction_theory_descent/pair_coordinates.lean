module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triple_coordinates
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction

import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The group coordinate of a good-pair overlap determines the three
face coordinates over the marked initial point. -/
theorem goodPairTripleCoordinates {K : Type u} [Field K] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of K))} (a : EdidinGrahamStablePair (K := K) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))))) (X : StackOver (Spec (CommRingCat.of K))) :
    let G := (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
    let p := (a.principalProjection q).left
    let R := twoFibreProductStack p p
    let f := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} p p
    let s := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p p
    let t := a.cechGroupTransition q
    ∀ (act : DmStackGroupAction (G := G) X.X X.toBase)
      (u : StackInGroupoids.Hom (a.principalCover q).X X.X)
      (O : DmTorsorActionOverlap p u act),
      O.transition.vcomp (actFst X.toBase) = t →
      ∀ (D : StackInGroupoids.{u}) (i j k : StackInGroupoids.Hom D R),
      i.vcomp f = k.vcomp f → i.vcomp s = j.vcomp f → j.vcomp s = k.vcomp s →
      ∃ τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase),
        (i.vcomp O.transition).vcomp (actFst X.toBase) =
          (τ.vcomp act.faceDrop).vcomp (actFst X.toBase) ∧
        (j.vcomp O.transition).vcomp (actFst X.toBase) =
          (τ.vcomp (act.assoc.vcomp act.actWhisker)).vcomp (actFst X.toBase) ∧
        (k.vcomp O.transition).vcomp (actFst X.toBase) =
          (τ.vcomp act.mulWhisker).vcomp (actFst X.toBase) ∧
        (i.vcomp f).vcomp u =
          τ.vcomp (act.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor G X)) := by
  intro G p R f s t act u O ht D i j k h₀ h₁ h₂
  let x := (i.vcomp f).vcomp u
  have hx : (i.vcomp t).vcomp (groupToBase (G := G)) = x.vcomp X.toBase := by
    rw [← ht]
    apply strongTrans_eq_of_pt (P := yoneda.obj (Spec (CommRingCat.of K)))
    intro W y
    let V : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op W⟩
    let z := (i.app V).toFunctor.obj y
    let b := (O.transition.app V).toFunctor.obj z
    exact Discrete.eq_of_hom (b.iso.hom ≫
      (X.toBase.app V).toFunctor.map ((O.before.inv.as.app V).toNatTrans.app z))
  obtain ⟨τ, h, hi, hj, hk⟩ := cechActionTripleCoordinates a q X act D i j k x h₀ h₁ h₂ hx
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · rw [strongTrans_vcomp_assoc, ht, hi]
  · rw [strongTrans_vcomp_assoc, ht, hj]
  · rw [strongTrans_vcomp_assoc, ht, hk]
  · rw [act.faceDrop_snd]
    exact h.symm

end HodgeAtoms.Stack
