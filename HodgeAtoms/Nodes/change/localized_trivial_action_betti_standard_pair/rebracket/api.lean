module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- Rebracketing a triple 2-fibre product over `S` gives a fibre-wise equivalence over `S`
compatible with the projections to all three factors. -/
theorem exists_twoFibreProduct_rebracket_both {S : Scheme.{u}} (X Y Z : StackOver S) :
    ∃ e : StackOver.Hom
      (StackOver.twoFibreProduct
        (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)))
        (toBaseHomL Z))
      (StackOver.twoFibreProduct
        (toBaseHomL X)
        (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z)))),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp
          ((StackOver.twoFibreProductSnd (toBaseHomL X)
              (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z)))).left.vcomp
            (StackOver.twoFibreProductSnd (toBaseHomL Y) (toBaseHomL Z)).left))
        (StackOver.twoFibreProductSnd
          (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)))
          (toBaseHomL Z)).left) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp
          (StackOver.twoFibreProductFst (toBaseHomL X)
            (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z)))).left)
        ((StackOver.twoFibreProductFst
            (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)))
            (toBaseHomL Z)).left.vcomp
          (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL Y)).left)) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp
          ((StackOver.twoFibreProductSnd (toBaseHomL X)
              (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z)))).left.vcomp
            (StackOver.twoFibreProductFst (toBaseHomL Y) (toBaseHomL Z)).left))
        ((StackOver.twoFibreProductFst
            (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)))
            (toBaseHomL Z)).left.vcomp
          (StackOver.twoFibreProductSnd (toBaseHomL X) (toBaseHomL Y)).left)) := by
  have aux : ∀
      (fX : X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (_ : fX = X.toBase)
      (fY : Y.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (_ : fY = Y.toBase)
      (fZ : Z.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (_ : fZ = Z.toBase)
      (fXY : (twoFibreProductStack fX fY).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (_ : fXY = (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fX fY).vcomp fX)
      (fYZ : (twoFibreProductStack fY fZ).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (_ : fYZ = (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fY fZ).vcomp fY),
      ∃ (e : StackInGroupoids.Hom (twoFibreProductStack fXY fZ) (twoFibreProductStack fX fYZ)),
        e.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fX fYZ).vcomp X.toBase) =
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fXY fZ).vcomp
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fX fY).vcomp X.toBase) ∧
        e.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e.vcomp ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fX fYZ).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fY fZ)))
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fXY fZ)) ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fX fYZ))
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fXY fZ).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fX fY))) ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e.vcomp ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fX fYZ).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fY fZ)))
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fXY fZ).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fX fY))) := by
    intro fX hfX fY hfY fZ hfZ fXY hfXY fYZ hfYZ
    subst hfX; subst hfY; subst hfZ; subst hfXY; subst hfYZ
    obtain ⟨⟨e, eF, eH, eE, -, -, -⟩, -⟩ :=
      HodgeAtoms.Stack.twoFibreProduct_rebracket.{u, u + 1, u, u + 1}
        X.toBase Y.toBase Z.toBase
    let f := X.toBase
    let g := Y.toBase
    let k := Z.toBase
    let fstR := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
      (Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g k) g)
    let fstL := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f) k
    let fstXY := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let τ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f) k)
        (G := (schemeStack S).toSchPseudofunctor))
        (e.hom.vcomp (fstR.vcomp f)) (fstL.vcomp (fstXY.vcomp f)) :=
      (Bicategory.associator e.hom fstR f).symm ≪≫
        Bicategory.whiskerRightIso eF f ≪≫
        Bicategory.associator fstL fstXY f
    refine ⟨e.hom, HodgeAtoms.hom_schemeStack_eq_of_iso τ, ?_, ⟨eE⟩, ⟨eF⟩, ⟨eH⟩⟩
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact Bicategory.Equivalence.isEquivalence_hom_app e
      (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
  have hfXY : (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y))).left =
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL X).left (toBaseHomL Y).left).vcomp
        (toBaseHomL X).left := by
    rw [toBaseHomL_left]
    change (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL X).left
      (toBaseHomL Y).left).vcomp X.toBase = _
    rw [toBaseHomL_left]
  have hfYZ : (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z))).left =
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL Y).left (toBaseHomL Z).left).vcomp
        (toBaseHomL Y).left := by
    rw [toBaseHomL_left]
    change (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL Y).left
      (toBaseHomL Z).left).vcomp Y.toBase = _
    rw [toBaseHomL_left]
  obtain ⟨e, hw, heq, ⟨hprojZ⟩, ⟨hprojX⟩, ⟨hprojY⟩⟩ := aux
    (toBaseHomL X).left (toBaseHomL_left X)
    (toBaseHomL Y).left (toBaseHomL_left Y)
    (toBaseHomL Z).left (toBaseHomL_left Z)
    (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y))).left hfXY
    (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z))).left hfYZ
  refine ⟨Over.homMk e hw, heq, ⟨hprojZ⟩, ⟨hprojX⟩, ⟨hprojY⟩⟩

end HodgeAtoms.Stack
