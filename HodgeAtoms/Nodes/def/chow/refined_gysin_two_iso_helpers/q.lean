module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The comparison map between the two 2-fibre products associated with a pair of
2-isomorphisms of the two arrows is a fibrewise equivalence, 2-isomorphic to the
canonical lift, and 2-Cartesian over both projections. -/
@[blueprint "refined_gysin_two_iso_q"]
theorem refinedGysin_twoIso_q {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (i i' : StackOver.Hom Y' Y) (g g' : StackOver.Hom Z Y)
    (α :
      let f : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := i.left
      let f' : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := i'.left
      f ≅ f')
    (β :
      let f : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
      let f' : Z.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g'.left
      f ≅ f') :
    let W := StackOver.twoFibreProduct g i
    let W' := StackOver.twoFibreProduct g' i'
    let θ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left ≫ g'.left ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left ≫ i'.left :=
      (Bicategory.whiskerLeftIso
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left) β).symm.trans
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left i.left).trans
          (Bicategory.whiskerLeftIso
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) α))
    ∃ q : StackOver.Hom W W',
      q.left.IsFiberwiseEquiv ∧
      Nonempty ((show W.X.toSchPseudofunctor ⟶ W'.X.toSchPseudofunctor from q.left) ≅
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g'.left i'.left
         (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left)
         (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) θ) ∧
      IsTwoCartesian q.left (StackOver.twoFibreProductFst g i).left
        (StackOver.twoFibreProductFst g' i').left
        (𝟙 Z.X.toSchPseudofunctor) ∧
      IsTwoCartesian q.left (StackOver.twoFibreProductSnd g i).left
        (StackOver.twoFibreProductSnd g' i').left
        (𝟙 Y'.X.toSchPseudofunctor) := by
  classical
  let W := StackOver.twoFibreProduct g i
  let W' := StackOver.twoFibreProduct g' i'
  let θ : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left ≫ g'.left ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left ≫ i'.left :=
    (Bicategory.whiskerLeftIso
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left) β).symm.trans
      ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g.left i.left).trans
        (Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) α))
  let qL : W.X.toSchPseudofunctor ⟶ W'.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g'.left i'.left
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) θ
  have hstr : ∀ (T : Scheme.{u}) (x : W.X.toSchPseudofunctor.obj (.mk (op T))),
      W'.str ((qL.app (.mk (op T))).toFunctor.obj x) = W.str x := by
    intro T x
    let e := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} g'.left i'.left
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) θ
    exact ((StackOver.Hom.str_app (StackOver.twoFibreProductFst g' i') T _).symm.trans
      (StacksBridge.str_eq_of_hom Z ((e.hom.as.app (.mk (op T))).toNatTrans.app x))).trans
      (StackOver.Hom.str_app (StackOver.twoFibreProductFst g i) T x)
  let q : StackOver.Hom W W' := StackOver.Hom.mk' qL hstr
  have hqeq : q.left.IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff q.left).2 fun T => ?_
    change ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g'.left i'.left
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) θ).app
        (.mk (op T))).toFunctor.IsEquivalence
    exact twoFiberProduct_lift_app_isEquivalence_of_iso
      (W := Y'.X.toSchPseudofunctor) (X := Z.X.toSchPseudofunctor) (Z := Y.X.toSchPseudofunctor)
      (s := i'.left) (t := i.left) (f' := g'.left) (g' := g.left)
      β.symm α.symm (.mk (op T))
  refine ⟨q, hqeq, ⟨Iso.refl _⟩, ?_, ?_⟩
  · let qL : W.X.toSchPseudofunctor ⟶ W'.X.toSchPseudofunctor := q.left
    let fL : W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
      (StackOver.twoFibreProductFst g i).left
    let fL' : W'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
      (StackOver.twoFibreProductFst g' i').left
    let eZ : qL ≫ fL' ≅ fL ≫ (𝟙 Z.X.toSchPseudofunctor) :=
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} g'.left i'.left
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) θ).trans
        (Bicategory.rightUnitor fL).symm
    exact isTwoCartesian_of_isFiberwiseEquiv hqeq
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X) eZ.hom.as fun U =>
        ⟨eZ.inv.as.app U, congrArg (fun x => x.as.app U) eZ.hom_inv_id,
          congrArg (fun x => x.as.app U) eZ.inv_hom_id⟩
  · let qL : W.X.toSchPseudofunctor ⟶ W'.X.toSchPseudofunctor := q.left
    let sL : W.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
      (StackOver.twoFibreProductSnd g i).left
    let sL' : W'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
      (StackOver.twoFibreProductSnd g' i').left
    let eY : qL ≫ sL' ≅ sL ≫ (𝟙 Y'.X.toSchPseudofunctor) :=
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} g'.left i'.left
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left i.left)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left i.left) θ).trans
        (Bicategory.rightUnitor sL).symm
    exact isTwoCartesian_of_isFiberwiseEquiv hqeq
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Y'.X) eY.hom.as fun U =>
        ⟨eY.inv.as.app U, congrArg (fun x => x.as.app U) eY.hom_inv_id,
          congrArg (fun x => x.as.app U) eY.inv_hom_id⟩

end HodgeAtoms.Stack
