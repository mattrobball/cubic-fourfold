module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_group_transition
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_cech_translation_laws
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import Mathlib.Data.FunLike.Fintype

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The arrow into the action groupoid determined by the actual torsor
translation and the old face of a marked projection. -/
@[blueprint "good_pair_cech_action_transition"]
def EdidinGrahamStablePair.cechActionTransition {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) (X : StackOver (Spec (CommRingCat.of k))) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let cover := (a.principalProjection q).left
    let K := twoFibreProductStack cover cover
    let first : StackInGroupoids.Hom K (a.principalCover q).X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cover cover
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let toU : StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z (schemeStackMap a.pair.torsorObject.π.left)
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X) →
    (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (a.principalCover q).X.toSchPseudofunctor)
      (G := (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor))
      (p.vcomp X.toBase) (toU.vcomp (schemeStackMap a.pair.torsorObject.E.hom))) →
    {τ : StackInGroupoids.Hom K (groupSchemeActionProduct T.X X).X //
      τ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeOverStack T.X).toBase X.toBase) = a.cechGroupTransition q ∧
      τ.vcomp (groupSchemeActionProjectionPseudofunctor T.X X) = first.vcomp p} := by
  intro T cover K first z toU p e
  let g := a.cechGroupTransition q
  let old := first.vcomp p
  have baseAgreement : g.vcomp (schemeOverStack T.X).toBase = old.vcomp X.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj (Spec (CommRingCat.of k)))
    intro W x
    let t := (((fppfTorsorCechTranslation (G := T.X) a.pair.torsorObject.π z).app ⟨op W⟩).toFunctor.obj x).down.as
    have oldLift := (fppfTorsorCechTranslationLaws (G := T.X) a.pair.torsorObject.π z ⟨op W⟩ x).2.1
    have baseMark := Discrete.eq_of_hom ((e.inv.as.app ⟨op W⟩).toNatTrans.app x.fst)
    change (t ≫ (fst T.X a.pair.torsorObject.E).left) ≫ T.X.hom =
      (((p.vcomp X.toBase).app ⟨op W⟩).toFunctor.obj x.fst).down.as
    calc
      _ = (t ≫ (snd T.X a.pair.torsorObject.E).left) ≫ a.pair.torsorObject.E.hom := by
        rw [Category.assoc, Category.assoc, Over.w (fst T.X a.pair.torsorObject.E),
          Over.w (snd T.X a.pair.torsorObject.E)]
      _ = _ := (congrArg (· ≫ a.pair.torsorObject.E.hom) oldLift).trans baseMark
  exact ⟨schemeStackPullbackPair g old baseAgreement, schemeStackPullbackPair_fst g old baseAgreement,
    schemeStackPullbackPair_snd g old baseAgreement⟩

end HodgeAtoms.Stack
