module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.group_mul
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction

import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On any compatible three overlaps, the two successive changes of lift and
the initial marked point determine a map into the domain of action associativity.
Its group projections recover all three changes of lift. -/
theorem cechActionTripleCoordinates {K : Type u} [Field K] {r : ℕ} {v d : ℤ}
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
    ∀ (act : DmStackGroupAction (G := G) X.X X.toBase) (D : StackInGroupoids.{u})
      (i j k : StackInGroupoids.Hom D R) (x : StackInGroupoids.Hom D X.X),
      i.vcomp f = k.vcomp f → i.vcomp s = j.vcomp f → j.vcomp s = k.vcomp s →
      (i.vcomp t).vcomp (groupToBase (G := G)) = x.vcomp X.toBase →
      ∃ τ : StackInGroupoids.Hom D (tripDom (G := G) X.toBase),
        τ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} (gSqToS (G := G)) X.toBase) = x ∧
        (τ.vcomp act.faceDrop).vcomp (actFst X.toBase) = i.vcomp t ∧
        (τ.vcomp (act.assoc.vcomp act.actWhisker)).vcomp (actFst X.toBase) = j.vcomp t ∧
        (τ.vcomp act.mulWhisker).vcomp (actFst X.toBase) = k.vcomp t := by
  intro G p R f s t act D i j k x h₀ h₁ h₂ hx
  let g := groupToBase (G := G)
  have h : (j.vcomp t).vcomp g = (i.vcomp t).vcomp g := by
    apply strongTrans_eq_of_pt (P := yoneda.obj (Spec (CommRingCat.of K)))
    intro W b
    let V : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op W⟩
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let coord := fun l : StackInGroupoids.Hom D (a.principalCover q).X =>
      ((l.app V).toFunctor.obj b).snd.down.as
    obtain ⟨m, hm, hn, _⟩ := fppfCechTranslation_mul (G := G) a.pair.torsorObject.π z V
      ((i.app V).toFunctor.obj b) ((j.app V).toFunctor.obj b) ((k.app V).toFunctor.obj b)
      (congrArg coord h₀) (congrArg coord h₁) (congrArg coord h₂)
    exact (congrArg (· ≫ G.hom) hm.symm).trans ((show (m ≫ (fst G G).left) ≫ G.hom =
      (m ≫ (snd G G).left) ≫ G.hom by rw [Category.assoc, Category.assoc, Over.w, Over.w]).trans
      (congrArg (· ≫ G.hom) hn))
  let w := schemeStackPullbackPair (j.vcomp t) (i.vcomp t) h
  have hf : w.vcomp gSqFst = j.vcomp t := schemeStackPullbackPair_fst _ _ h
  have hs : w.vcomp gSqSnd = i.vcomp t := schemeStackPullbackPair_snd _ _ h
  have hm := cechGroupTransition_mul a q X act D i j k w h₀ h₁ h₂ hf hs
  have hw : w.vcomp (gSqToS (G := G)) = x.vcomp X.toBase := by
    unfold gSqToS
    rw [← strongTrans_vcomp_assoc, hf]
    exact h.trans hx
  let τ := schemeStackPullbackPair w x hw
  have ht : τ.vcomp (tripFst X.toBase) = w := schemeStackPullbackPair_fst _ _ hw
  refine ⟨τ, schemeStackPullbackPair_snd _ _ hw, ?_, ?_, ?_⟩
  · rw [strongTrans_vcomp_assoc, act.faceDrop_fst, ← strongTrans_vcomp_assoc, ht, hs]
  · rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc act.assoc,
      act.actWhisker_fst, act.assoc_fst, ← strongTrans_vcomp_assoc, ht, hf]
  · rw [strongTrans_vcomp_assoc, act.mulWhisker_fst, ← strongTrans_vcomp_assoc, ht, hm]

end HodgeAtoms.Stack
