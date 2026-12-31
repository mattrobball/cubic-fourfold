module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cech_mul
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A map into the group square with coordinates given by two successive
changes of lift multiplies to the group coordinate of the composite change. -/
theorem cechGroupTransition_mul {K : Type u} [Field K] {r : ℕ} {v d : ℤ}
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
      (i j k : StackInGroupoids.Hom D R) (w : StackInGroupoids.Hom D (gSq (G := G))),
      i.vcomp f = k.vcomp f → i.vcomp s = j.vcomp f → j.vcomp s = k.vcomp s →
      w.vcomp gSqFst = j.vcomp t → w.vcomp gSqSnd = i.vcomp t →
      w.vcomp act.mulStack = k.vcomp t := by
  intro G p R f s t act D i j k w h₀ h₁ h₂ hf hs
  apply strongTrans_eq_of_pt (P := yoneda.obj G.left)
  intro W b
  let V : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op W⟩
  let z := (StackOver.twoFibreProductSnd q a.classifying).left
  let coord := fun l : StackInGroupoids.Hom D (a.principalCover q).X =>
    ((l.app V).toFunctor.obj b).snd.down.as
  obtain ⟨m, hm, hn, hμ⟩ := fppfCechTranslation_mul (G := G) a.pair.torsorObject.π z V
    ((i.app V).toFunctor.obj b) ((j.app V).toFunctor.obj b) ((k.app V).toFunctor.obj b)
    (congrArg coord h₀) (congrArg coord h₁) (congrArg coord h₂)
  let x := (w.app V).toFunctor.obj b
  let y : (overStack (G ⊗ G)).toSchPseudofunctor.obj V := ⟨⟨m⟩⟩
  let L := fun l : StackInGroupoids.Hom (overStack (G ⊗ G)) (schemeStack G.left) =>
    ((l.app V).toFunctor.obj y).down.as
  let H := fun l : StackInGroupoids.Hom D (schemeStack G.left) =>
    ((l.app V).toFunctor.obj b).down.as
  have e : ((act.schemeProdCompare.app V).toFunctor.obj y).fst = x.fst := by
    apply ULift.ext
    apply Discrete.ext
    exact (congrArg L act.schemeProdCompare_fst).trans (hm.trans (congrArg H hf.symm))
  have e' : ((act.schemeProdCompare.app V).toFunctor.obj y).snd = x.snd := by
    apply ULift.ext
    apply Discrete.ext
    exact (congrArg L act.schemeProdCompare_snd).trans (hn.trans (congrArg H hs.symm))
  have thin : ∀ {u v : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj V}
      (p q : u ⟶ v), p = q := by
    intro u v p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    exact congrArg _ (Subsingleton.elim p q)
  let jx : (act.schemeProdCompare.app V).toFunctor.obj y ≅ x :=
    Limits.CategoricalPullback.mkIso (eqToIso e) (eqToIso e') (thin _ _)
  have h := Pseudofunctor.ofPresheaf.eq_of_hom ((act.mulStack.app V).toFunctor.map jx.inv)
  exact h.trans ((congrArg L act.mulStack_eq_monoidal).trans hμ)

end HodgeAtoms.Stack
