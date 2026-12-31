module
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_group_transition
import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_laws

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- On the principal overlap the Čech group coordinate acts on the first marked
point to give the second, also after identifying the test scheme by equality. -/
theorem mixedTorsorCechAct {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
    let p := (a.principalProjection q).left
    let U := a.pair.torsorObject
    letI := U.act
    ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : (twoFibreProductStack p p).toSchPseudofunctor.obj V)
      (W : Over (Spec (CommRingCat.of k))) (h : W.left = V.as.unop)
      (g : W ⟶ T.X) (x y : W ⟶ U.E),
      g.left = eqToHom h ≫ (((a.cechGroupTransition q).app V).toFunctor.obj w).down.as →
      x.left = eqToHom h ≫ w.fst.snd.down.as →
      y.left = eqToHom h ≫ w.snd.snd.down.as → g • x = y := by
  intro T p U V w W h g x y hg hx hy
  let z := (StackOver.twoFibreProductSnd q a.classifying).left
  let t := (((fppfTorsorCechTranslation (G := T.X) U.π z).app V).toFunctor.obj w).down.as
  have hs : t ≫ (snd T.X U.E).left = w.fst.snd.down.as :=
    (fppfTorsorCechTranslationLaws (G := T.X) U.π z V w).2.1
  have ha : t ≫ γ[T.X, U.E].left = w.snd.snd.down.as :=
    (fppfTorsorCechTranslationLaws (G := T.X) U.π z V w).1
  change g.left = eqToHom h ≫ t ≫ (fst T.X U.E).left at hg
  let l : W ⟶ T.X ⊗ U.E := Over.homMk (eqToHom h ≫ t) (by
    rw [← Over.w (fst T.X U.E), ← Category.assoc, Category.assoc (eqToHom h) t (fst T.X U.E).left,
      ← hg, Over.w])
  have hl : lift g x = l := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      apply Over.OverMorphism.ext
      exact hg.trans (Category.assoc _ _ _).symm
    · rw [lift_snd]
      apply Over.OverMorphism.ext
      exact hx.trans ((congrArg (eqToHom h ≫ ·) hs.symm).trans (Category.assoc _ _ _).symm)
  change lift g x ≫ γ[T.X, U.E] = y
  rw [hl]
  apply Over.OverMorphism.ext
  exact (Category.assoc _ _ _).trans ((congrArg (eqToHom h ≫ ·) ha).trans hy.symm)
end HodgeAtoms
