module

public import HodgeAtoms.Nodes.Concepts.good_pair_cech_group_transition
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_laws

/-!
# The torus coordinate of the overlap of a restricted cover
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A map of principal covers of two mixed stages of one good pair, which lies over the torsor of the
pair, respects the torus coordinates of the overlaps. -/
theorem cechGroupTransition_restriction {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q Q' : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (q' : StackOver.Hom Q' (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :
    let U := a.pair.torsorObject
    let P := a.principalCover q
    let P' := a.principalCover q'
    let cover := (a.principalProjection q).left
    let cover' := (a.principalProjection q').left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap U.π.left)
    let u' : StackInGroupoids.Hom P'.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q' a.classifying).left
        (schemeStackMap U.π.left)
    ∀ κ : StackInGroupoids.Hom P'.X P.X, κ.vcomp u = u' →
    ∀ κ₂ : StackInGroupoids.Hom (twoFibreProductStack cover' cover')
        (twoFibreProductStack cover cover),
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} cover' cover').vcomp κ =
        κ₂.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} cover cover) →
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover' cover').vcomp κ =
        κ₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} cover cover) →
      a.cechGroupTransition q' = κ₂.vcomp (a.cechGroupTransition q) := by
  intro U P P' cover cover' u u' κ hκ κ₂ hf₂ hs₂
  apply strongTrans_eq_of_pt
    (P := yoneda.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left)
  intro W b
  let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨Opposite.op W⟩
  let z := (StackOver.twoFibreProductSnd q a.classifying).left
  let z' := (StackOver.twoFibreProductSnd q' a.classifying).left
  let x := ((κ₂.app V).toFunctor.obj b)
  let y :=
    (((fppfTorsorCechTranslation
      (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      a.pair.torsorObject.π z).app V).toFunctor.obj x).down.as
  have hL := fppfTorsorCechTranslationLaws
    (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
    a.pair.torsorObject.π z V x
  have hL' := fppfTorsorCechTranslationLaws
    (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
    a.pair.torsorObject.π z' V b
  have e_fst : x.fst.snd.down.as = b.fst.snd.down.as := by
    have h1 := congrArg (fun l : StackInGroupoids.Hom
        (twoFibreProductStack cover' cover') P.X =>
      (((l.vcomp u).app V).toFunctor.obj b).down.as) hf₂
    have h2 := congrArg (fun l : StackInGroupoids.Hom P'.X (schemeStack U.E.left) =>
      (((l.app V).toFunctor.obj b.fst)).down.as) hκ
    exact h1.symm.trans h2
  have e_snd : x.snd.snd.down.as = b.snd.snd.down.as := by
    have h1 := congrArg (fun l : StackInGroupoids.Hom
        (twoFibreProductStack cover' cover') P.X =>
      (((l.vcomp u).app V).toFunctor.obj b).down.as) hs₂
    have h2 := congrArg (fun l : StackInGroupoids.Hom P'.X (schemeStack U.E.left) =>
      (((l.app V).toFunctor.obj b.snd)).down.as) hκ
    exact h1.symm.trans h2
  have hy : y = (((fppfTorsorCechTranslation
      (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      a.pair.torsorObject.π z').app V).toFunctor.obj b).down.as :=
    hL'.2.2 y (hL.1.trans e_snd) (hL.2.1.trans e_fst)
  exact congrArg (· ≫ Over.Hom.left (CartesianMonoidalCategory.fst _ _)) hy.symm

end HodgeAtoms
