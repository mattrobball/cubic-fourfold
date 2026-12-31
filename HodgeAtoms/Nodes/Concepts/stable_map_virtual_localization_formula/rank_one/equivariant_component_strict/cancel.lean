module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- If the composite of `p` with `j` equals the composite of `q` with `j`, and every
component of `j` is injective on objects and faithful, then `p` equals `q`. -/
@[blueprint "HodgeAtoms.cancelStrongTransOfInjective"]
theorem cancelStrongTransOfInjective {A B C : StackInGroupoids.{0}}
    (j : StackInGroupoids.Hom B C) (hj : ∀ b, Function.Injective (j.app b).toFunctor.obj)
    (hf : ∀ b, (j.app b).toFunctor.Faithful) {p q : StackInGroupoids.Hom A B}
    (e : p.vcomp j = q.vcomp j) : p = q := by
  have hobj : ∀ V y, (p.app V).toFunctor.obj y = (q.app V).toFunctor.obj y :=
    fun V y => hj V (Functor.congr_obj (congrArg (fun t => (t.app V).toFunctor) e) y)
  refine cat_strongTrans_ext (fun V => ?_) (fun {a b} v x => ?_)
  · apply Cat.Hom.ext
    have := hf V
    have faithful_heq : ∀ {X X' Y Y' : B.toSchPseudofunctor.obj V} (hX : X = X') (hY : Y = Y')
        {f : X ⟶ Y} {g : X' ⟶ Y'},
        HEq ((j.app V).toFunctor.map f) ((j.app V).toFunctor.map g) → HEq f g := by
      intro X X' Y Y' hX hY f g h
      subst hX
      subst hY
      exact heq_of_eq (((j.app V).toFunctor.map_injective_iff f g).mp (eq_of_heq h))
    exact Functor.hext (hobj V) (fun y y' f =>
      faithful_heq (hobj V y) (hobj V y')
        (Functor.hcongr_hom (congrArg (fun t => (t.app V).toFunctor) e) f))
  · have := hf b
    have cancel_heq : ∀ {X X' Z Z' : B.toSchPseudofunctor.obj b}
        {W W' : C.toSchPseudofunctor.obj b}
        (hX : X = X') (hZ : Z = Z') (hW : W = W')
        {fp : X ⟶ Z} {fq : X' ⟶ Z'}
        {kp : (j.app b).toFunctor.obj Z ⟶ W} {kq : (j.app b).toFunctor.obj Z' ⟶ W'}
        (hk : HEq kp kq) {invkq : W' ⟶ (j.app b).toFunctor.obj Z'}
        (hcomp : kq ≫ invkq = 𝟙 ((j.app b).toFunctor.obj Z'))
        (h : HEq ((j.app b).toFunctor.map fp ≫ kp) ((j.app b).toFunctor.map fq ≫ kq)),
        HEq fp fq := by
      intro X X' Z Z' W W' hX hZ hW fp fq kp kq hk invkq hcomp h
      subst hX
      subst hZ
      subst hW
      have hkk : kp = kq := eq_of_heq hk
      subst hkk
      have hEq : (j.app b).toFunctor.map fp ≫ kp = (j.app b).toFunctor.map fq ≫ kp :=
        eq_of_heq h
      have h2 := congrArg (fun m => m ≫ invkq) hEq
      rw [Category.assoc, Category.assoc, hcomp, Category.comp_id, Category.comp_id] at h2
      exact heq_of_eq (((j.app b).toFunctor.map_injective_iff fp fq).mp h2)
    have hk : HEq ((j.naturality v).hom.toNatTrans.app ((p.app a).toFunctor.obj x))
        ((j.naturality v).hom.toNatTrans.app ((q.app a).toFunctor.obj x)) :=
      congr_arg_heq (fun y => (j.naturality v).hom.toNatTrans.app y) (hobj a x)
    have hcomp : (j.naturality v).hom.toNatTrans.app ((q.app a).toFunctor.obj x) ≫
          (j.naturality v).inv.toNatTrans.app ((q.app a).toFunctor.obj x) =
        𝟙 ((j.app b).toFunctor.obj
          ((B.toSchPseudofunctor.map v).toFunctor.obj ((q.app a).toFunctor.obj x))) := by
      simp
    have hHEq : HEq ((j.app b).toFunctor.map ((p.naturality v).hom.toNatTrans.app x) ≫
          (j.naturality v).hom.toNatTrans.app ((p.app a).toFunctor.obj x))
        ((j.app b).toFunctor.map ((q.naturality v).hom.toNatTrans.app x) ≫
          (j.naturality v).hom.toNatTrans.app ((q.app a).toFunctor.obj x)) :=
      (heq_of_eq (Pseudofunctor.StrongTrans.comp_naturality_hom_app p j v x)).symm.trans
        ((congr_arg_heq (fun t => (t.naturality v).hom.toNatTrans.app x) e).trans
          (heq_of_eq (Pseudofunctor.StrongTrans.comp_naturality_hom_app q j v x)))
    exact cancel_heq (hobj b ((A.toSchPseudofunctor.map v).toFunctor.obj x))
      (congrArg (B.toSchPseudofunctor.map v).toFunctor.obj (hobj a x))
      (congrArg (C.toSchPseudofunctor.map v).toFunctor.obj
        (congrArg (j.app a).toFunctor.obj (hobj a x)))
      hk hcomp hHEq

end HodgeAtoms
