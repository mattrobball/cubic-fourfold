module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.action_transport.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The translated first point and the second point of the principal overlap have the same base. -/
theorem mixedOverlapBase {k : Type} [Field k] {r : ℕ} {v : ℤ}
    (X : AffineEquivariantDMStack k r)
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1,0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
    (p : StackInGroupoids.Hom P.X M.X)
    (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t),
    let second := TauCeti.Stack.twoFiberProduct.snd.{1,0} cover cover
    (second ≫ p) ≫ M.toBase = ((a.cechActionTransition q M p e).val ≫ act.smul) ≫ M.toBase := by
  intro S T M q P U z u t cover act p e
  let K := (twoFibreProductStack cover cover).toSchPseudofunctor
  let second := TauCeti.Stack.twoFiberProduct.snd.{1,0} cover cover
  let τ := a.cechActionTransition q M p e
  let w : K ⟶ M.X.toSchPseudofunctor := τ.val.vcomp act.smul
  let π := schemeStackMap U.π.left
  let ρ := twoFibreProductComm.{0,1} z π
  let δ := twoFibreProductComm.{0,1} cover cover
  have base : (second ≫ p) ≫ M.toBase = w ≫ M.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    let W := LocallyDiscrete.mk (op V)
    have em := Discrete.eq_of_hom (cellAt e.hom W x.snd)
    have el := Discrete.eq_of_hom (cellAt e.inv W x.fst)
    have same : x.snd.snd.down.as ≫ U.π.left = x.fst.snd.down.as ≫ U.π.left :=
      Discrete.eq_of_hom (cellAt ρ.inv W x.snd ≫
        (z.app W).toFunctor.map (cellAt δ.inv W x) ≫ cellAt ρ.hom W x.fst)
    have ep : x.snd.snd.down.as ≫ U.E.hom = x.fst.snd.down.as ≫ U.E.hom := by
      rw [← Over.w U.π, ← Category.assoc, same, Category.assoc]
    have ht := congrArg (fun f => (f.app W).toFunctor.obj x) τ.property.2
    have hw := congrArg (fun f => ((f.app W).toFunctor.obj
      ((τ.val.app W).toFunctor.obj x)).down.as) act.smul_over
    exact em.trans (ep.trans (el.trans ((congrArg (fun b =>
      ((M.toBase.app W).toFunctor.obj b).down.as) ht.symm).trans hw.symm)))
  exact base
end HodgeAtoms
