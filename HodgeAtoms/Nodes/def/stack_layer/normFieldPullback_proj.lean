module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

open _root_.HodgeAtoms.Stack.IntegralSubstack

universe u v w

attribute [local instance] CategoryTheory.uliftCategory

@[blueprint "normFieldPullback_proj"]
theorem normFieldPullback_proj {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (ν : normalizationDatum X W)
    {U T : Scheme.{u}} (a : T ⟶ U) (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
    (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left ν.birationalOpenMap.left))
    (tOpen : StackInGroupoids.Hom (schemeStack T) ν.birationalOpen.X)
    (tS : StackInGroupoids.Hom (schemeStack T) ν.sourceWhole.W.toStack)
    (hm_open : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
        (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left ν.birationalOpenMap.left))) tOpen))
    (hm_S : Nonempty (Pseudofunctor.StrongTrans.Modification
      (tS.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
        (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left ν.birationalOpenMap.left)))))
    (hm_W : Nonempty (Pseudofunctor.StrongTrans.Modification
      (tOpen.vcomp (ν.birationalOpenMap.left.vcomp (selectedCoarseDenseAffineOpen X W).2.1.left))
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1)))) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      ((tS.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).vcomp
        (ν.nu.left.vcomp (selectedCoarseDenseAffineOpen X W).2.1.left))
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map g ≫ (selectedCoarseDenseAffineOpen X W).2.2.2.1))) := by
  let AW := selectedCoarseDenseAffineOpen X W
  let ma := HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left ν.birationalOpenMap.left
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left ν.birationalOpenMap.left
  have hTwo : Nonempty (Pseudofunctor.StrongTrans.Modification
      (fst.vcomp ν.nu.left) (snd.vcomp ν.birationalOpenMap.left)) :=
    ⟨(twoFibreProductComm.{u, u + 1} ν.nu.left ν.birationalOpenMap.left).hom.as⟩
  have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((tS.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).vcomp
        (ν.nu.left.vcomp AW.2.1.left))
      ((ma.vcomp (tProd.vcomp fst)).vcomp (ν.nu.left.vcomp AW.2.1.left))) :=
    (hm_S.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ (ν.nu.left.vcomp AW.2.1.left)).as)
  have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((ma.vcomp (tProd.vcomp fst)).vcomp (ν.nu.left.vcomp AW.2.1.left))
      (ma.vcomp (tProd.vcomp ((fst.vcomp ν.nu.left).vcomp AW.2.1.left)))) :=
    nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.associator ma (tProd.vcomp fst) (ν.nu.left.vcomp AW.2.1.left)).hom.as⟩)
      (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft ma ((Pseudofunctor.StrongTrans.associator tProd fst (ν.nu.left.vcomp AW.2.1.left)).hom)).as⟩)
        (⟨(Pseudofunctor.StrongTrans.whiskerLeft ma (Pseudofunctor.StrongTrans.whiskerLeft tProd ((Pseudofunctor.StrongTrans.associator fst ν.nu.left AW.2.1.left).inv))).as⟩))
  have h3 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (ma.vcomp (tProd.vcomp ((fst.vcomp ν.nu.left).vcomp AW.2.1.left)))
      (ma.vcomp (tProd.vcomp ((snd.vcomp ν.birationalOpenMap.left).vcomp AW.2.1.left)))) :=
    (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft ma ⟨Γ⟩).as) (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft tProd ⟨Γ⟩).as) (hTwo.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ AW.2.1.left).as)))
  have h4 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (ma.vcomp (tProd.vcomp ((snd.vcomp ν.birationalOpenMap.left).vcomp AW.2.1.left)))
      ((ma.vcomp (tProd.vcomp snd)).vcomp (ν.birationalOpenMap.left.vcomp AW.2.1.left))) :=
    nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft ma (Pseudofunctor.StrongTrans.whiskerLeft tProd ((Pseudofunctor.StrongTrans.associator snd ν.birationalOpenMap.left AW.2.1.left).hom))).as⟩)
      (nonempty_modification_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft ma ((Pseudofunctor.StrongTrans.associator tProd snd (ν.birationalOpenMap.left.vcomp AW.2.1.left)).inv)).as⟩)
        (⟨(Pseudofunctor.StrongTrans.associator ma (tProd.vcomp snd) (ν.birationalOpenMap.left.vcomp AW.2.1.left)).inv.as⟩))
  have h5 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((ma.vcomp (tProd.vcomp snd)).vcomp (ν.birationalOpenMap.left.vcomp AW.2.1.left))
      (tOpen.vcomp (ν.birationalOpenMap.left.vcomp AW.2.1.left))) :=
    (hm_open.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ (ν.birationalOpenMap.left.vcomp AW.2.1.left)).as)
  exact nonempty_modification_trans h1 (nonempty_modification_trans h2 (nonempty_modification_trans h3 (nonempty_modification_trans h4 (nonempty_modification_trans h5 hm_W))))

end HodgeAtoms.Stack
