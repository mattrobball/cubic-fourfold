module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- The restriction generator computation for the hom components of the
fibre comparisons `quotientPicard_slicePushforwardFibreIso`: for one
restriction arrow `g : W0 ⟶ V` over `U`, one object `x`, one test object
`T` over `W0` and one section `q` of the forward transport of the
restriction of `x`, the component at `W0` applied to the generator
`[q, 0]`, followed by forward transport back to the slice over its left
object and by the restriction comparison of pushforwards along the left
component of `g`, equals the corresponding forward transport of the
`V`-comparison applied to `[q, 0]`.  Both sides are the transported
generator `[fwdSection q, 0]`. -/
@[blueprint "quotient_picard_slice_pushforward_restriction"]
theorem quotientPicard_slicePushforward_restriction_generator
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    (θ : ∀ V : Over U, (fwdFunctor J d.left d.right d.hom U V) ⋙
          (QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) ⋙
          (fwdFunctor J e.left e.right e.hom U V))
    (hθ : ∀ (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left)
        (W : Over V)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ V).hom.app x).toIso.hom.hom.hom.app (op W)
            ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                (((J.over U).overPullback AddCommGrpCat.{w} V).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) q) =
          fwdOfSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W
            ((x.torsor.toMap
              ((abelianSheafToGrpSheaf (J.over V.left)).map
                ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W))
              (fwdSection J d.left d.right d.hom U V x W q)))
    (V W0 : Over U) (g : W0 ⟶ V)
    (x : sliceQuotientObjects J d.left d.right d.hom V.left) (T : Over W0)
    (q : ((fwdFunctor J d.left d.right d.hom U W0).obj
      ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.sheaf.obj.obj
      (op T)) :
    (QuotientObject.restrictionComparisonComponent sq.left sq.right sq.w.symm g.left x).hom.toIso.hom.hom.hom.app
        (op (W0.iteratedSliceForward.obj T))
        (fwdSection J e.left e.right e.hom U W0
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm W0.left).obj
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) T
          (((θ W0).hom.app
              ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)
            ).toIso.hom.hom.hom.app (op T)
              ((((fwdFunctor J d.left d.right d.hom U W0).obj
                  ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap
                ((abelianSheafToGrpSheaf ((J.over U).over W0)).map
                  (((J.over U).overPullback AddCommGrpCat.{w} W0).map
                    ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op T) q))) =
      fwdSection J e.left e.right e.hom U V
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)
        ((Over.map g).obj T)
        (((θ V).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj T))
          ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf ((J.over U).over V)).map
              (((J.over U).overPullback AddCommGrpCat.{w} V).map
                ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
              (op ((Over.map g).obj T))
            (fwdOfSection J d.left d.right d.hom U V x ((Over.map g).obj T)
              (fwdSection J d.left d.right d.hom U W0
                ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q)))) := by
  have hL : fwdSection J e.left e.right e.hom U W0
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm W0.left).obj
          ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) T
        (((θ W0).hom.app
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)
          ).toIso.hom.hom.hom.app (op T)
            ((((fwdFunctor J d.left d.right d.hom U W0).obj
                ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over W0)).map
                (((J.over U).overPullback AddCommGrpCat.{w} W0).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op T) q)) =
      (((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x).torsor.toMap
        ((abelianSheafToGrpSheaf (J.over W0.left)).map
          ((J.overPullback AddCommGrpCat.{w} W0.left).map sq.left))).hom.app
        (op (W0.iteratedSliceForward.obj T))
        (fwdSection J d.left d.right d.hom U W0
          ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q) := by
    rw [hθ W0 _ T q]
    exact fwdSection_fwdOfSection J e.left e.right e.hom U W0 _ T _
  have hβ : (QuotientObject.restrictionComparisonComponent sq.left sq.right sq.w.symm g.left x).hom.toIso.hom.hom.hom.app
        (op (W0.iteratedSliceForward.obj T))
        ((((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x).torsor.toMap
          ((abelianSheafToGrpSheaf (J.over W0.left)).map
            ((J.overPullback AddCommGrpCat.{w} W0.left).map sq.left))).hom.app
          (op (W0.iteratedSliceForward.obj T))
          (fwdSection J d.left d.right d.hom U W0
            ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q)) =
      (x.torsor.toMap
        ((abelianSheafToGrpSheaf (J.over V.left)).map
          ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
        (op (V.iteratedSliceForward.obj ((Over.map g).obj T)))
        (fwdSection J d.left d.right d.hom U W0
          ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q) := by
    have h := congrFun (congrArg (fun k => k.hom.app (op (W0.iteratedSliceForward.obj T)))
      (QuotientObject.restrictionComparisonComponent_toMap sq.left sq.right sq.w.symm g.left x))
      (fwdSection J d.left d.right d.hom U W0
        ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q)
    exact h.trans (by rfl)
  have hR : fwdSection J e.left e.right e.hom U V
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)
        ((Over.map g).obj T)
        (((θ V).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj T))
          ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf ((J.over U).over V)).map
              (((J.over U).overPullback AddCommGrpCat.{w} V).map
                ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
              (op ((Over.map g).obj T))
            (fwdOfSection J d.left d.right d.hom U V x ((Over.map g).obj T)
              (fwdSection J d.left d.right d.hom U W0
                ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q)))) =
      (x.torsor.toMap
        ((abelianSheafToGrpSheaf (J.over V.left)).map
          ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
        (op (V.iteratedSliceForward.obj ((Over.map g).obj T)))
        (fwdSection J d.left d.right d.hom U W0
          ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q) := by
    rw [hθ V x ((Over.map g).obj T) _]
    exact (fwdSection_fwdOfSection J e.left e.right e.hom U V _ ((Over.map g).obj T) _).trans
      (congrArg (fun s => (x.torsor.toMap
          ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
          (op (V.iteratedSliceForward.obj ((Over.map g).obj T))) s)
        (fwdSection_fwdOfSection J d.left d.right d.hom U V x ((Over.map g).obj T) _))
  exact (congrArg (fun s => (QuotientObject.restrictionComparisonComponent sq.left sq.right sq.w.symm g.left x).hom.toIso.hom.hom.hom.app
      (op (W0.iteratedSliceForward.obj T)) s) hL).trans (hβ.trans hR.symm)

end HodgeAtoms.Stack
