module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- The canonical fibre-wise equivalence from the scheme stack of the pullback
`pullback P.hom Q.hom` over `S` to the 2-fibre product of the scheme stacks of `P` and `Q`
over `S`, compatible with both projections up to isomorphism. -/
theorem exists_schemeStackOverPullbackMap_both {S : Scheme.{u}} (P Q : Over S) :
    ∃ e : StackOver.Hom
      (⟨schemeStack (pullback P.hom Q.hom),
        schemeStackMap (pullback.fst P.hom Q.hom ≫ P.hom)⟩ : StackOver S)
      (StackOver.twoFibreProduct
        (toBaseHomL (⟨schemeStack P.left, schemeStackMap P.hom⟩ : StackOver S))
        (toBaseHomL (⟨schemeStack Q.left, schemeStackMap Q.hom⟩ : StackOver S))),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (StackOver.twoFibreProductFst
          (toBaseHomL (⟨schemeStack P.left, schemeStackMap P.hom⟩ : StackOver S))
          (toBaseHomL (⟨schemeStack Q.left, schemeStackMap Q.hom⟩ : StackOver S))).left)
        (schemeStackMap (pullback.fst P.hom Q.hom))) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (StackOver.twoFibreProductSnd
          (toBaseHomL (⟨schemeStack P.left, schemeStackMap P.hom⟩ : StackOver S))
          (toBaseHomL (⟨schemeStack Q.left, schemeStackMap Q.hom⟩ : StackOver S))).left)
        (schemeStackMap (pullback.snd P.hom Q.hom))) := by
  have aux : ∀
      (fP : (schemeStackOver P).X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (_ : fP = schemeStackMap P.hom)
      (fQ : (schemeStackOver Q).X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (_ : fQ = schemeStackMap Q.hom),
      ∃ (e : StackInGroupoids.Hom (schemeStackOver (overProd P Q)).X (twoFibreProductStack fP fQ)),
        e.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fP fQ).vcomp (schemeStackOver P).toBase) =
          (schemeStackOver (overProd P Q)).toBase ∧
        e.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fP fQ))
          (schemeStackMap (pullback.fst P.hom Q.hom))) ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fP fQ))
          (schemeStackMap (pullback.snd P.hom Q.hom))) := by
    intro fP hfP fQ hfQ
    subst hfP; subst hfQ
    let A := schemeStackMap (pullback.fst P.hom Q.hom)
    let B := schemeStackMap (pullback.snd P.hom Q.hom)
    let h : Pseudofunctor.StrongTrans.vcomp A (schemeStackMap P.hom) =
        Pseudofunctor.StrongTrans.vcomp B (schemeStackMap Q.hom) := by
      rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
      exact congrArg schemeStackMap pullback.condition
    let φ := schemeStackPullbackPair A B h
    have hw : φ.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (schemeStackMap P.hom) (schemeStackMap Q.hom)).vcomp (schemeStackOver P).toBase) =
        (schemeStackOver (overProd P Q)).toBase := by
      apply strongTrans_eq_of_pt (P := yoneda.obj S)
      intro T x
      change (((φ.app ⟨op T⟩).toFunctor.obj x).fst.down.as) ≫ P.hom =
        x.down.as ≫ (pullback.fst P.hom Q.hom ≫ P.hom)
      have hφfst : ((φ.app ⟨op T⟩).toFunctor.obj x).fst =
          ULift.up (Discrete.mk (x.down.as ≫ pullback.fst P.hom Q.hom)) := rfl
      rw [hφfst]
      change (x.down.as ≫ pullback.fst P.hom Q.hom) ≫ P.hom =
        x.down.as ≫ (pullback.fst P.hom Q.hom ≫ P.hom)
      rw [Category.assoc]
    have hprojFst : φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (schemeStackMap P.hom) (schemeStackMap Q.hom)) =
        schemeStackMap (pullback.fst P.hom Q.hom) := by
      apply strongTrans_eq_of_pt (P := yoneda.obj P.left)
      intro T x
      change (((φ.app ⟨op T⟩).toFunctor.obj x).fst.down.as) =
        x.down.as ≫ pullback.fst P.hom Q.hom
      have hφfst : ((φ.app ⟨op T⟩).toFunctor.obj x).fst =
          ULift.up (Discrete.mk (x.down.as ≫ pullback.fst P.hom Q.hom)) := rfl
      rw [hφfst]
    have hprojSnd : φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (schemeStackMap P.hom) (schemeStackMap Q.hom)) =
        schemeStackMap (pullback.snd P.hom Q.hom) := by
      apply strongTrans_eq_of_pt (P := yoneda.obj Q.left)
      intro T x
      change (((φ.app ⟨op T⟩).toFunctor.obj x).snd.down.as) =
        x.down.as ≫ pullback.snd P.hom Q.hom
      have hφsnd : ((φ.app ⟨op T⟩).toFunctor.obj x).snd =
          ULift.up (Discrete.mk (x.down.as ≫ pullback.snd P.hom Q.hom)) := rfl
      rw [hφsnd]
    refine ⟨φ, hw, schemeStackPullbackPair_isFiberwiseEquiv P.hom Q.hom, ?_, ?_⟩
    · rw [hprojFst]
      exact ⟨Iso.refl _⟩
    · rw [hprojSnd]
      exact ⟨Iso.refl _⟩
  obtain ⟨e, hw, heq, hFst, hSnd⟩ := aux
    (toBaseHomL (schemeStackOver P)).left (toBaseHomL_left (schemeStackOver P))
    (toBaseHomL (schemeStackOver Q)).left (toBaseHomL_left (schemeStackOver Q))
  refine ⟨Over.homMk e hw, heq, ?_, ?_⟩
  · exact hFst
  · exact hSnd

end HodgeAtoms.Stack
