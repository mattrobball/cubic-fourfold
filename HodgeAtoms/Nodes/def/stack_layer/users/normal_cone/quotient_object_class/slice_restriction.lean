module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws

/-!
# Classes of quotient objects on a slice site and along roofs

The class of an object of a quotient stack does not change when the object is regarded on a slice
site. A map between quotient stacks which completes a roof of maps of presentations acts on classes
through the roof.
-/

public section

set_option autoImplicit false

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]

/-- Let `x` be an object of `[B/A]` over the source of `V ⟶ U`. The class of `x`, regarded as an
object over `V` of the quotient stack of the restrictions to the slice site over `U`, goes to the
class of `x` under every comparison of the cokernel of the restricted map with the restricted
cokernel. -/
theorem quotientObjectClass_sliceRestriction {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{w}] (V : Over U)
    (x : sliceQuotientObjects J A B d V.left)
    (κ : cokernel ((J.overPullback AddCommGrpCat.{w} U).map d) ⟶
      (J.overPullback AddCommGrpCat.{w} U).obj (cokernel d))
    (hκ : cokernel.π ((J.overPullback AddCommGrpCat.{w} U).map d) ≫ κ =
      (J.overPullback AddCommGrpCat.{w} U).map (cokernel.π d)) :
    κ.hom.app (op V) (quotientObjectClass V ((fwdFunctor J A B d U V).obj x)) =
      quotientObjectClass V.left x := by
  refine quotientObjectClass_unique V.left x _ fun W p => ?_
  let W' : Over V := V.iteratedSliceBackward.obj W
  have h := congrArg (κ.hom.app (op W'.left)) (quotientObjectClass_spec V
    ((fwdFunctor J A B d U V).obj x) W' (fwdOfSection J A B d U V x W' p))
  have h₁ : κ.hom.app (op W'.left) ((cokernel.π ((J.overPullback AddCommGrpCat.{w} U).map d)).hom.app
      (op W'.left) (((fwdFunctor J A B d U V).obj x).toB W' (fwdOfSection J A B d U V x W' p))) =
      (cokernel.π d).hom.app (op W.left) (x.toB W p) :=
    (ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op W'.left)) hκ)
      (((fwdFunctor J A B d U V).obj x).toB W' (fwdOfSection J A B d U V x W' p))).trans
      (congrArg ((cokernel.π d).hom.app (op W.left)) (fwdFunctor_toB J A B d U V x W' p))
  exact h₁.symm.trans (h.trans (NatTrans.naturality_apply κ.hom W'.hom.op _))

/-- Let `l` and `m` be maps of presentations from `r` to `a` and `b`, and `F` a map from the
quotient stack of `a` to that of `b` such that the pushforward along `l` followed by `F` is the
pushforward along `m` on an object. If an object `z` of the quotient stack of `a` is isomorphic to
the pushforward along `l` of `y`, then the class of `F z` is that of the pushforward along `m`
of `y`. -/
theorem quotientObjectClass_of_roof [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {r a b : Arrow (Sheaf J AddCommGrpCat.{w})} (l : r ⟶ a) (m : r ⟶ b) (U : C)
    (F : sliceQuotientObjects J a.left a.right a.hom U ⥤
      sliceQuotientObjects J b.left b.right b.hom U)
    (y : sliceQuotientObjects J r.left r.right r.hom U)
    (hF : Nonempty (F.obj ((QuotientObject.slicePushforward l.left l.right l.w.symm U).obj y) ≅
      (QuotientObject.slicePushforward m.left m.right m.w.symm U).obj y))
    (z : sliceQuotientObjects J a.left a.right a.hom U)
    (hz : Nonempty ((QuotientObject.slicePushforward l.left l.right l.w.symm U).obj y ≅ z)) :
    quotientObjectClass U z =
        (cokernel.map r.hom a.hom l.left l.right l.w.symm.symm).hom.app (op U)
          (quotientObjectClass U y) ∧
      quotientObjectClass U (F.obj z) =
        (cokernel.map r.hom b.hom m.left m.right m.w.symm.symm).hom.app (op U)
          (quotientObjectClass U y) := by
  obtain ⟨i⟩ := hF
  obtain ⟨j⟩ := hz
  exact ⟨(quotientObjectClass_eq_of_hom U j.inv).trans
      (quotientObjectClass_slicePushforward l.left l.right l.w.symm U y),
    ((quotientObjectClass_eq_of_hom U (F.map j.inv)).trans
      (quotientObjectClass_eq_of_hom U i.hom)).trans
      (quotientObjectClass_slicePushforward m.left m.right m.w.symm U y)⟩

end HodgeAtoms.Stack
