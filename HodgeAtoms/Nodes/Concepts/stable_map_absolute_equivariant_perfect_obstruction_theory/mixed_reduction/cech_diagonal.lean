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
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The good-pair action transition on the diagonal of the principal cover
is the unit section at the chosen projection to the acted-on stack. -/
theorem cechActionTransition_unit {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))} (a : EdidinGrahamStablePair (K := k) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))))) (X : StackOver (Spec (CommRingCat.of k))) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let cover := (a.principalProjection q).left
    let K := twoFibreProductStack cover cover
    let _first : StackInGroupoids.Hom K (a.principalCover q).X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cover cover
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let toU : StackInGroupoids.Hom (a.principalCover q).X (schemeStack a.pair.torsorObject.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z (schemeStackMap a.pair.torsorObject.π.left)
    ∀ (act : DmStackGroupAction (G := T.X) X.X X.toBase)
    (p : StackInGroupoids.Hom (a.principalCover q).X X.X)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (a.principalCover q).X.toSchPseudofunctor)
      (G := (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor))
      (p.vcomp X.toBase) (toU.vcomp (schemeStackMap a.pair.torsorObject.E.hom))),
    (TauCeti.Stack.twoFiberProduct.lift.{u+1,u} cover cover (𝟙 _) (𝟙 _) (Iso.refl _)).vcomp (a.cechActionTransition q X p e).val =
      p.vcomp act.unitMap := by
  intro T cover K first z toU act p e
  let d := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} cover cover (𝟙 _) (𝟙 _) (Iso.refl _)
  let τ := a.cechActionTransition q X p e
  apply equivariantLinearization_hbq_action_product_hom_ext (X := X.X)
    (Y := (a.principalCover q).X) (G := T.X) (toBase := X.toBase)
  · rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc p, act.unitMap_fst]
    have ht : τ.val.vcomp (actFst X.toBase) = a.cechGroupTransition q := τ.property.1
    rw [ht]
    apply strongTrans_eq_of_pt (P := yoneda.obj T.X.left)
    intro W x
    let V : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op W⟩
    have hd := fppfCechTranslation_unit (G := T.X) a.pair.torsorObject.π z V
      ((d.app V).toFunctor.obj x) rfl
    have h := Discrete.eq_of_hom ((e.inv.as.app V).toNatTrans.app x)
    exact hd.trans (congrArg (· ≫ η[T.X].left) h)
  · have hd : d.vcomp first = Pseudofunctor.StrongTrans.id _ :=
      lift_fst_eq cover cover (𝟙 _) (𝟙 _) (Iso.refl _)
    have ht := τ.property.2
    rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc p, act.unitMap_snd, ht,
      ← strongTrans_vcomp_assoc, hd]
    exact (Category.id_comp (obj := StackInGroupoids.{u}) p).trans
      (Category.comp_id (obj := StackInGroupoids.{u}) p).symm

end HodgeAtoms.Stack
