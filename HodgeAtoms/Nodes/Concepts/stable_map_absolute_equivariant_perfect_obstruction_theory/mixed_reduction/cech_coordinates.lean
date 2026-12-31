module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triple_coordinates
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction

import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.cech_unit

import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_lift_aug
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cech_act
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The action product point on a principal overlap consists of the first
stable map and the group element taking the first lift to the second. -/
theorem cechActionCoordinates {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) (X : StackOver (Spec (CommRingCat.of k))) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
    let cover := (a.principalProjection q).left
    let K := twoFibreProductStack cover cover
    let _first : StackInGroupoids.Hom K (a.principalCover q).X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} cover cover
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let toU : StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap a.pair.torsorObject.π.left)
    letI := a.pair.torsorObject.act
    ∀
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (a.principalCover q).X.toSchPseudofunctor)
      (G := (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor))
      (p.vcomp X.toBase) (toU.vcomp (schemeStackMap a.pair.torsorObject.E.hom))),
    ∀ V (x : K.toSchPseudofunctor.obj V),
    let y := (((a.cechActionTransition q X p e).val.app V).toFunctor.obj x)
    y.snd = (p.app V).toFunctor.obj x.fst ∧
      ∃ (k₀ : V.as.unop ⟶ Spec (CommRingCat.of k)) (g : Over.mk k₀ ⟶ T.X)
        (u : Over.mk k₀ ⟶ a.pair.torsorObject.E),
        y.fst.down.as = g.left ∧ x.fst.snd.down.as = u.left ∧
          x.snd.snd.down.as = (g • u).left := by
  intro T cover K first z toU p e V x y
  let τ := a.cechActionTransition q X p e
  refine ⟨congrArg (fun f : StackInGroupoids.Hom K X.X => (Pseudofunctor.StrongTrans.app f V).toFunctor.obj x)
    τ.property.2, ?_⟩
  let E := a.pair.torsorObject.E
  let t := (((fppfTorsorCechTranslation (G := T.X) a.pair.torsorObject.π z).app V).toFunctor.obj x).down.as
  let W := Over.mk (t ≫ (T.X ⊗ E).hom)
  let m : W ⟶ T.X ⊗ E := Over.homMk t rfl
  let g := m ≫ fst T.X E
  let u := m ≫ snd T.X E
  let v := m ≫ γ[T.X, E]
  have h := fppfTorsorCechTranslationLaws (G := T.X) a.pair.torsorObject.π z V x
  have hg : y.fst.down.as = g.left :=
    congrArg (fun f : StackInGroupoids.Hom K (schemeStack T.X.left) =>
      ((f.app V).toFunctor.obj x).down.as) τ.property.1
  have he : g • u = v := mixedTorsorCechAct a q V x W rfl g u v
    (Category.id_comp _).symm (h.2.1.trans (Category.id_comp _).symm)
    (h.1.trans (Category.id_comp _).symm)
  exact ⟨W.hom, g, u, hg, h.2.1.symm, h.1.symm.trans (congrArg Over.Hom.left he.symm)⟩

end HodgeAtoms.Stack
