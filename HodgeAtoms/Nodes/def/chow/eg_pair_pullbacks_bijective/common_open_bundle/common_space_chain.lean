module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Comparing two mixed spaces through a 2-fibre product of their bases

For `q : Q ⟶ D` and two maps `A ⟶ D`, `B ⟶ D`, the 2-fibre product of `Q ×_D A` and `Q ×_D B` over
`Q` is the base change of `A ×_D B` along `Q ×_D A ⟶ A`. An equivalence of stacks compatible with
maps to a third stack over a base scheme is an equivalence over that scheme.
-/

public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `A ×_D B` is `W` as a stack over `A`, and `U` is the base change of `W` along
`Q ×_D A ⟶ A`, then the 2-fibre product of `Q ×_D A` and `Q ×_D B` over `Q` is `U`, as a stack
over `Q ×_D A`. -/
theorem twoFiber_common_overEquiv {Q D A B W U : SchPseudofunctor.{u}} (q : Q ⟶ D) (cA : A ⟶ D)
    (cB : B ⟶ D) (w : W ⟶ A) (k : U ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q cA)
    (hW : ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} cA cB ⟶ W,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ w ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} cA cB))
    (hU : ∃ G : U ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q cA) w,
      (∀ X, (G.app X).toFunctor.IsEquivalence) ∧
      Nonempty (G ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q cA) w ≅ k)) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q cA)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q cB) ⟶ U,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ k ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q cA)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q cB)) := by
  obtain ⟨F, hF, ⟨cF⟩⟩ := hW
  obtain ⟨L, hL, ⟨cL⟩, -⟩ := twoFiber_leftIso_overEquiv
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q cA) cB
  exact overEquiv_trans (twoFiber_paste_overEquiv
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q cA) q cB)
    (overEquiv_trans ⟨L, hL, ⟨cL⟩⟩
      (overEquiv_trans (overEquiv_symm (twoFiber_paste_overEquiv
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q cA) cA cB))
        (overEquiv_trans (twoFiber_rightLeg_overEquiv
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q cA) _ w F cF hF)
          (overEquiv_symm hU))))

/-- A map of stacks that is compatible, up to a 2-morphism, with maps of stacks over `S` to a
third stack commutes with the structure maps to `S`. -/
theorem toBase_eq_of_overIso {S : Scheme.{u}} {P U M : StackOver S}
    (F : P.X.toSchPseudofunctor ⟶ U.X.toSchPseudofunctor) (k : StackOver.Hom U M)
    (p : StackOver.Hom P M) (c : F ≫ k.left ≅ p.left) : F ≫ U.toBase = P.toBase :=
  strongTrans_eq_of_pt (P := yoneda.obj S) fun T x =>
    ((k.str_app T ((F.app ⟨op T⟩).toFunctor.obj x)).symm.trans
      (hom_eq (yoneda.obj S) ((M.toBase.app ⟨op T⟩).toFunctor.map
        ((c.hom.as.app ⟨op T⟩).toNatTrans.app x)))).trans (p.str_app T x)

/-- A fibrewise equivalence `P ⟶ U` compatible with maps of stacks over `S` to a third stack `M`
is an equivalence of stacks over `S`: it and its quasi-inverse are maps over `S`. -/
theorem exists_overHom_of_overEquiv {S : Scheme.{u}} {P U M : StackOver S}
    (k : StackOver.Hom U M) (p : StackOver.Hom P M)
    (h : ∃ F : P.X.toSchPseudofunctor ⟶ U.X.toSchPseudofunctor,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧ Nonempty (F ≫ k.left ≅ p.left)) :
    ∃ (e : StackOver.Hom P U) (eInv : StackOver.Hom U P),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor) (G := P.X.toSchPseudofunctor))
        (e.left.vcomp eInv.left) (Pseudofunctor.StrongTrans.id P.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := U.X.toSchPseudofunctor) (G := U.X.toSchPseudofunctor))
        (eInv.left.vcomp e.left) (Pseudofunctor.StrongTrans.id U.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
        (e.left.vcomp k.left) p.left) := by
  obtain ⟨F, hF, ⟨cF⟩⟩ := h
  have := hF
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence F
  let k' : U.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := k.left
  let c' : E.inv ≫ p.left ≅ k' := whiskerLeftIso E.inv cF.symm ≪≫
    (α_ E.inv F k').symm ≪≫ whiskerRightIso E.counit k' ≪≫ λ_ k'
  exact ⟨CategoryTheory.Over.homMk F (toBase_eq_of_overIso F k p cF),
    CategoryTheory.Over.homMk E.inv (toBase_eq_of_overIso E.inv p k c'),
    ⟨E.unit.symm⟩, ⟨E.counit⟩, ⟨cF⟩⟩

end HodgeAtoms.Stack
