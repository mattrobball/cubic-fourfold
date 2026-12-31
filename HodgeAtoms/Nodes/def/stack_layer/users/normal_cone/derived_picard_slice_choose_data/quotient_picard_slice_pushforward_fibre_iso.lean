module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- The fibre comparison between forward slice transport and push-forward:
transporting to the slice site and then pushing forward along the restricted
square is naturally isomorphic to pushing forward and then transporting. The
comparison sends the generator `[q, 0]` to the transported generator. -/
@[blueprint "quotient_picard_slice_pushforward_fibre_iso"]
theorem quotientPicard_slicePushforwardFibreIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) (V : Over U) :
    ∃ θ : (fwdFunctor J d.left d.right d.hom U V) ⋙
          (QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) ⋙
          (fwdFunctor J e.left e.right e.hom U V),
      ∀ (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op W)),
        (θ.hom.app x).toIso.hom.hom.hom.app (op W)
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
              (fwdSection J d.left d.right d.hom U V x W q)) := by
  -- The pushed-forward group homomorphism for `sq.left` over `V.left` is the
  -- restricted group homomorphism over `V` on the slice site.
  have hφ : ((abelianSheafToGrpSheaf ((J.over U).over V)).map
        (((J.over U).overPullback AddCommGrpCat.{w} V).map
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left))) =
      (V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w} ((J.over U).over V)
        (J.over V.left)).map
        ((abelianSheafToGrpSheaf (J.over V.left)).map
          ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left)) := by
    rfl
  -- The torsor-level comparison at each `x`, with its generator formula.
  have key : ∀ x : sliceQuotientObjects J d.left d.right d.hom V.left,
      ∃ iso : (((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.map
            ((abelianSheafToGrpSheaf ((J.over U).over V)).map
              (((J.over U).overPullback AddCommGrpCat.{w} V).map
                ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))) ≅
          (((fwdFunctor J e.left e.right e.hom U V).obj
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).torsor),
        ∀ (W : Over V)
          (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op W)),
          fwdSection J e.left e.right e.hom U V
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W
              (iso.hom.hom.hom.app (op W)
                ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                  ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                    (((J.over U).overPullback AddCommGrpCat.{w} V).map
                      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) q)) =
            (x.torsor.toMap
              ((abelianSheafToGrpSheaf (J.over V.left)).map
                ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W))
              (fwdSection J d.left d.right d.hom U V x W q) := by
    intro x
    let e₁ : (((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf) ⟶
        (V.iteratedSliceForward.sheafPushforwardContinuous (Type w) ((J.over U).over V)
          (J.over V.left)).obj x.torsor.sheaf :=
      ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom (fwdSection J d.left d.right d.hom U V x W.unop)
          naturality := by
            intro X Y f
            cases X with
            | op W =>
            cases Y with
            | op Z =>
              ext p
              exact fwdSection_map J d.left d.right d.hom U V x f.unop p }
    let d₁ : ((((fwdFunctor J e.left e.right e.hom U V).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).torsor.sheaf)) ⟶
        (V.iteratedSliceForward.sheafPushforwardContinuous (Type w) ((J.over U).over V)
          (J.over V.left)).obj
          (x.torsor.map ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).sheaf :=
      ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom
            (fwdSection J e.left e.right e.hom U V
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W.unop)
          naturality := by
            intro X Y f
            cases X with
            | op W =>
            cases Y with
            | op Z =>
              ext p
              exact fwdSection_map J e.left e.right e.hom U V
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)
                f.unop p }
    let iso0 := x.torsor.mapRestrictComparison V.iteratedSliceForward
      ((abelianSheafToGrpSheaf (J.over V.left)).map
        ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))
      (((fwdFunctor J d.left d.right d.hom U V).obj x).torsor :
        Sheaf.Torsor ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w}
          ((J.over U).over V) (J.over V.left)).obj
          ((abelianSheafToGrpSheaf (J.over V.left)).obj (d.left.over V.left))))
      e₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((d.left.over U).over V) W).surjective g
        exact fwdSection_smul J d.left d.right d.hom U V x W.unop a.toAdd p)
      (((fwdFunctor J e.left e.right e.hom U V).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).torsor :
        Sheaf.Torsor ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w}
          ((J.over U).over V) (J.over V.left)).obj
          ((abelianSheafToGrpSheaf (J.over V.left)).obj (e.left.over V.left))))
      d₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((e.left.over U).over V) W).surjective g
        exact fwdSection_smul J e.left e.right e.hom U V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W.unop a.toAdd p)
    refine ⟨iso0, ?_⟩
    intro W q
    have h1 := x.torsor.mapRestrictComparison_hom_hom_comp V.iteratedSliceForward
      ((abelianSheafToGrpSheaf (J.over V.left)).map
        ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))
      (((fwdFunctor J d.left d.right d.hom U V).obj x).torsor :
        Sheaf.Torsor ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w}
          ((J.over U).over V) (J.over V.left)).obj
          ((abelianSheafToGrpSheaf (J.over V.left)).obj (d.left.over V.left))))
      e₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((d.left.over U).over V) W).surjective g
        exact fwdSection_smul J d.left d.right d.hom U V x W.unop a.toAdd p)
      (((fwdFunctor J e.left e.right e.hom U V).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).torsor :
        Sheaf.Torsor ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w}
          ((J.over U).over V) (J.over V.left)).obj
          ((abelianSheafToGrpSheaf (J.over V.left)).obj (e.left.over V.left))))
      d₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((e.left.over U).over V) W).surjective g
        exact fwdSection_smul J e.left e.right e.hom U V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W.unop a.toAdd p)
    have h2 := x.torsor.toMap_mapRestrictIso_hom V.iteratedSliceForward
      ((abelianSheafToGrpSheaf (J.over V.left)).map
        ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))
      (((fwdFunctor J d.left d.right d.hom U V).obj x).torsor :
        Sheaf.Torsor ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w}
          ((J.over U).over V) (J.over V.left)).obj
          ((abelianSheafToGrpSheaf (J.over V.left)).obj (d.left.over V.left))))
      e₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((d.left.over U).over V) W).surjective g
        exact fwdSection_smul J d.left d.right d.hom U V x W.unop a.toAdd p)
    have hhom : ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
          ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w} ((J.over U).over V)
            (J.over V.left)).map
            ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left)))) ≫
          iso0.hom.hom) ≫ d₁ =
        e₁ ≫ (V.iteratedSliceForward.sheafPushforwardContinuous (Type w) ((J.over U).over V)
          (J.over V.left)).map
          (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))) := by
      calc ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w} ((J.over U).over V)
                (J.over V.left)).map
                ((abelianSheafToGrpSheaf (J.over V.left)).map
                  ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left)))) ≫
              iso0.hom.hom) ≫ d₁
          = ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w} ((J.over U).over V)
                (J.over V.left)).map
                ((abelianSheafToGrpSheaf (J.over V.left)).map
                  ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left)))) ≫
              (iso0.hom.hom ≫ d₁)) := Category.assoc _ _ _
        _ = ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w} ((J.over U).over V)
                (J.over V.left)).map
                ((abelianSheafToGrpSheaf (J.over V.left)).map
                  ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left)))) ≫
              (x.torsor.mapRestrictIso V.iteratedSliceForward
                ((abelianSheafToGrpSheaf (J.over V.left)).map
                  ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))
                (((fwdFunctor J d.left d.right d.hom U V).obj x).torsor :
                  Sheaf.Torsor ((V.iteratedSliceForward.sheafPushforwardContinuous GrpCat.{w}
                    ((J.over U).over V) (J.over V.left)).obj
                    ((abelianSheafToGrpSheaf (J.over V.left)).obj (d.left.over V.left))))
                e₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((d.left.over U).over V) W).surjective g
        exact fwdSection_smul J d.left d.right d.hom U V x W.unop a.toAdd p)).hom.hom) := congrArg _ h1
        _ = e₁ ≫ (V.iteratedSliceForward.sheafPushforwardContinuous (Type w) ((J.over U).over V)
              (J.over V.left)).map
              (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
                ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))) := h2
    have hsec := congrFun (congrArg (fun f => f.hom.app (op W)) hhom) q
    exact hsec
  -- The map to `B` of a push-forward on a generator.
  have hgenPush : ∀ (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x).toB
          (V.iteratedSliceForward.obj W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
            ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
            (op (V.iteratedSliceForward.obj W)) p)
        = ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right).hom.app
            (op (V.iteratedSliceForward.obj W)) (x.toB (V.iteratedSliceForward.obj W) p) := by
    intro x W p
    have hspec := (Classical.choose_spec (x.exists_unique_pushforward_toB
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left)
      ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right)
      (((J.overPullback AddCommGrpCat.{w} V.left).map_commSq (CommSq.mk sq.w.symm)).w)
      (V.iteratedSliceForward.obj W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
        ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
        (op (V.iteratedSliceForward.obj W)) p))).1
    have h0 := hspec (𝟙 (V.iteratedSliceForward.obj W)) p 0 (by simp)
    show QuotientObject.pushforwardToB _ _ _ _ _ _ = _
    rw [QuotientObject.pushforwardToB_def]
    rw [op_id, CategoryTheory.Functor.map_id] at h0
    simp only [CategoryTheory.ConcreteCategory.id_apply, map_zero, add_zero] at h0
    exact h0
  -- Compatibility of the chosen torsor isomorphisms with the maps to `B`.
  have compat : ∀ (x : sliceQuotientObjects J d.left d.right d.hom V.left) (X : Over V)
      (p : ((QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj
        ((fwdFunctor J d.left d.right d.hom U V).obj x)).torsor.sheaf.obj.obj (op X)),
      ((fwdFunctor J e.left e.right e.hom U V).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB X
          ((Classical.choose (key x)).hom.hom.hom.app (op X) p)
        = ((QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj
        ((fwdFunctor J d.left d.right d.hom U V).obj x)).toB X p := by
    intro x X p
    have hex := ((fwdFunctor J d.left d.right d.hom U V).obj x).exists_unique_pushforward_toB
      (((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left))
      (((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.right))
      ((((J.over U).overPullback AddCommGrpCat.{w} V).map_commSq
        (CommSq.mk (((J.overPullback AddCommGrpCat.{w} U).map_commSq
          (CommSq.mk sq.w.symm)).w))).w)
      X p
    have hA : ∀ ⦃Y : Over V⦄ (g : Y ⟶ X)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op Y))
        (ν : ((e.left.over U).over V).obj.obj (op Y)),
        (((QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj
        ((fwdFunctor J d.left d.right d.hom U V).obj x)).torsor.sheaf.obj.map g.op p =
          abelianSheafToGrpSheafObjEquiv ((e.left.over U).over V) (op Y)
              (Multiplicative.ofAdd ν) •
            ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                (((J.over U).overPullback AddCommGrpCat.{w} V).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Y) q)) →
        ((e.right.over U).over V).obj.map g.op
            (((QuotientObject.slicePushforward
              ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
              ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
              (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj
            ((fwdFunctor J d.left d.right d.hom U V).obj x)).toB X p) =
          (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.right)).hom.app (op Y)
            (((fwdFunctor J d.left d.right d.hom U V).obj x).toB Y q) +
          (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map e.hom)).hom.app (op Y) ν := by
      intro Y g q ν hg
      have hspec := (Classical.choose_spec hex).1
      exact (congrArg (((e.right.over U).over V).obj.map g.op)
        (QuotientObject.pushforwardToB_def _ _ _ _ _ _)).trans (hspec g q ν hg)
    have hB : ∀ ⦃Y : Over V⦄ (g : Y ⟶ X)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op Y))
        (ν : ((e.left.over U).over V).obj.obj (op Y)),
        (((QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj
        ((fwdFunctor J d.left d.right d.hom U V).obj x)).torsor.sheaf.obj.map g.op p =
          abelianSheafToGrpSheafObjEquiv ((e.left.over U).over V) (op Y)
              (Multiplicative.ofAdd ν) •
            ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                (((J.over U).overPullback AddCommGrpCat.{w} V).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Y) q)) →
        ((e.right.over U).over V).obj.map g.op
            (((fwdFunctor J e.left e.right e.hom U V).obj
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB X
              ((Classical.choose (key x)).hom.hom.hom.app (op X) p)) =
          (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map sq.right)).hom.app (op Y)
            (((fwdFunctor J d.left d.right d.hom U V).obj x).toB Y q) +
          (((J.over U).overPullback AddCommGrpCat.{w} V).map
              ((J.overPullback AddCommGrpCat.{w} U).map e.hom)).hom.app (op Y) ν := by
      intro Y g q ν hg
      have hFd : ((fwdFunctor J d.left d.right d.hom U V).obj x).toB Y q =
          x.toB (V.iteratedSliceForward.obj Y)
            (fwdSection J d.left d.right d.hom U V x Y q) := by
        nth_rewrite 1 [← fwdOfSection_fwdSection J d.left d.right d.hom U V x Y q]
        exact fwdFunctor_toB J d.left d.right d.hom U V x Y
          (fwdSection J d.left d.right d.hom U V x Y q)
      have hBobj : ((fwdFunctor J e.left e.right e.hom U V).obj
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB Y
            ((Classical.choose (key x)).hom.hom.hom.app (op Y)
              ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                  (((J.over U).overPullback AddCommGrpCat.{w} V).map
                    ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Y) q)) =
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x).toB
            (V.iteratedSliceForward.obj Y)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj Y))
              (fwdSection J d.left d.right d.hom U V x Y q)) := by
        nth_rewrite 1 [← fwdOfSection_fwdSection J e.left e.right e.hom U V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) Y
          ((Classical.choose (key x)).hom.hom.hom.app (op Y)
            ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                (((J.over U).overPullback AddCommGrpCat.{w} V).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Y) q))]
        rw [fwdFunctor_toB]
        exact congrArg _
          ((Classical.choose_spec (key x)) Y q)
      calc ((e.right.over U).over V).obj.map g.op
              (((fwdFunctor J e.left e.right e.hom U V).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB X
                ((Classical.choose (key x)).hom.hom.hom.app (op X) p))
          = ((fwdFunctor J e.left e.right e.hom U V).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB Y
              ((((fwdFunctor J e.left e.right e.hom U V).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).torsor.sheaf.obj.map
                g.op) ((Classical.choose (key x)).hom.hom.hom.app (op X) p)) :=
            QuotientObject.toB_natural _ g _
        _ = ((fwdFunctor J e.left e.right e.hom U V).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB Y
              ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                ((((QuotientObject.slicePushforward
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
                  (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj
                ((fwdFunctor J d.left d.right d.hom U V).obj x)).torsor.sheaf.obj.map g.op) p)) :=
            congrArg _ (by
              have hnat : (Classical.choose (key x)).hom.hom.hom.app (op Y)
                    ((((QuotientObject.slicePushforward
                      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
                      ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
                      (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj
                    ((fwdFunctor J d.left d.right d.hom U V).obj x)).torsor.sheaf.obj.map g.op) p) =
                  ((((fwdFunctor J e.left e.right e.hom U V).obj
                    ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).torsor.sheaf.obj.map
                    g.op) ((Classical.choose (key x)).hom.hom.hom.app (op X) p)) :=
                CategoryTheory.NatTrans.naturality_apply ((Classical.choose (key x)).hom.hom.hom) g.op p
              exact hnat.symm)
        _ = ((fwdFunctor J e.left e.right e.hom U V).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB Y
              ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                (abelianSheafToGrpSheafObjEquiv ((e.left.over U).over V) (op Y)
                    (Multiplicative.ofAdd ν) •
                  ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                      (((J.over U).overPullback AddCommGrpCat.{w} V).map
                        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Y) q))) :=
            congrArg _ (congrArg _ hg)
        _ = ((fwdFunctor J e.left e.right e.hom U V).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB Y
              (abelianSheafToGrpSheafObjEquiv ((e.left.over U).over V) (op Y)
                  (Multiplicative.ofAdd ν) •
                ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                  ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                      (((J.over U).overPullback AddCommGrpCat.{w} V).map
                        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Y) q))) :=
            congrArg _ ((Classical.choose (key x)).hom.map_smul (op Y) _ _)
        _ = (((J.over U).overPullback AddCommGrpCat.{w} V).map
                ((J.overPullback AddCommGrpCat.{w} U).map e.hom)).hom.app (op Y) ν +
              ((fwdFunctor J e.left e.right e.hom U V).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB Y
                ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                  ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                      (((J.over U).overPullback AddCommGrpCat.{w} V).map
                        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Y) q)) :=
            QuotientObject.equivariant _ Y ν _
        _ = (((J.over U).overPullback AddCommGrpCat.{w} V).map
                ((J.overPullback AddCommGrpCat.{w} U).map sq.right)).hom.app (op Y)
              (((fwdFunctor J d.left d.right d.hom U V).obj x).toB Y q) +
            (((J.over U).overPullback AddCommGrpCat.{w} V).map
                ((J.overPullback AddCommGrpCat.{w} U).map e.hom)).hom.app (op Y) ν := by
            have h2 : ((fwdFunctor J e.left e.right e.hom U V).obj
                  ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB Y
                  ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                    ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                      ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                        (((J.over U).overPullback AddCommGrpCat.{w} V).map
                          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op Y) q)) =
                ((J.overPullback AddCommGrpCat.{w} V.left).map sq.right).hom.app
                  (op (V.iteratedSliceForward.obj Y))
                  (x.toB (V.iteratedSliceForward.obj Y)
                    (fwdSection J d.left d.right d.hom U V x Y q)) :=
              hBobj.trans (hgenPush x Y _)
            rw [h2, hFd]
            exact add_comm _ _
    exact hex.unique hB hA
  -- Compatibility for the inverse torsor isomorphisms.
  have compatInv : ∀ (x : sliceQuotientObjects J d.left d.right d.hom V.left) (X : Over V)
      (p : (((fwdFunctor J e.left e.right e.hom U V).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).torsor.sheaf.obj.obj
        (op X))),
      ((QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).obj
        ((fwdFunctor J d.left d.right d.hom U V).obj x)).toB X
          ((Classical.choose (key x)).inv.hom.hom.app (op X) p)
        = ((fwdFunctor J e.left e.right e.hom U V).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toB X p := by
    intro x X p
    have h := compat x X ((Classical.choose (key x)).inv.hom.hom.app (op X) p)
    have h2 : (Classical.choose (key x)).hom.hom.hom.app (op X)
        ((Classical.choose (key x)).inv.hom.hom.app (op X) p) = p := by
      have hh : ((Classical.choose (key x)).inv ≫
          (Classical.choose (key x)).hom).hom.hom.app (op X) p = p := by
        rw [(Classical.choose (key x)).inv_hom_id]
        simp
      exact hh
    rw [h2] at h
    exact h.symm
  refine ⟨NatIso.ofComponents (fun x => {
      hom := ⟨Classical.choose (key x), compat x⟩
      inv := ⟨(Classical.choose (key x)).symm, compatInv x⟩
      hom_inv_id := QuotientIso.ext (Classical.choose (key x)).self_symm_id
      inv_hom_id := QuotientIso.ext (Classical.choose (key x)).symm_self_id }) ?_, ?_⟩
  · intro x y f
    apply QuotientIso.ext
    apply Iso.ext
    apply CategoryTheory.Sheaf.Torsor.map_hom_ext
      (P := ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor)
      (φ := ((abelianSheafToGrpSheaf ((J.over U).over V)).map
        (((J.over U).overPullback AddCommGrpCat.{w} V).map
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left))))
    ext W q
    have hinj : Function.Injective (fwdSection J e.left e.right e.hom U V
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj y) W.unop) :=
      Function.LeftInverse.injective
        (fun p => fwdOfSection_fwdSection J e.left e.right e.hom U V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj y) W.unop p)
    apply hinj
    have hf1 : ∀ (s : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj W),
        fwdSection J d.left d.right d.hom U V y W.unop
            (((fwdFunctor J d.left d.right d.hom U V).map f).toIso.hom.hom.hom.app W s)
          = f.toIso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W.unop))
              (fwdSection J d.left d.right d.hom U V x W.unop s) := by
      intro s
      have h := fwdFunctor_map_app J d.left d.right d.hom U V f W.unop
        (fwdSection J d.left d.right d.hom U V x W.unop s)
      rw [fwdOfSection_fwdSection] at h
      have h2 := congrArg (fwdSection J d.left d.right d.hom U V y W.unop) h
      rwa [fwdSection_fwdOfSection] at h2
    have hf2 : ∀ (s : (((fwdFunctor J e.left e.right e.hom U V).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).torsor.sheaf.obj.obj W)),
        fwdSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj y) W.unop
            (((fwdFunctor J e.left e.right e.hom U V).map
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f)).toIso.hom.hom.hom.app W s)
          = ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f).toIso.hom.hom.hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              (fwdSection J e.left e.right e.hom U V
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W.unop s) := by
      intro s
      have h := fwdFunctor_map_app J e.left e.right e.hom U V
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f) W.unop
        (fwdSection J e.left e.right e.hom U V
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W.unop s)
      rw [fwdOfSection_fwdSection] at h
      have h2 := congrArg (fwdSection J e.left e.right e.hom U V
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj y) W.unop) h
      rwa [fwdSection_fwdOfSection] at h2
    have hcar1 : ∀ (s : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj W),
        ((QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).map
          ((fwdFunctor J d.left d.right d.hom U V).map f)).toIso.hom.hom.hom.app W
            ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                (((J.over U).overPullback AddCommGrpCat.{w} V).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app W s)
          = ((((fwdFunctor J d.left d.right d.hom U V).obj y).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                (((J.over U).overPullback AddCommGrpCat.{w} V).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app W
              (((fwdFunctor J d.left d.right d.hom U V).map f).toIso.hom.hom.hom.app W s)) := by
      intro s
      exact congrFun (congrArg (fun k => k.hom.app W)
        (QuotientIso.pushforwardCarrierMap_toMap
          (((J.over U).overPullback AddCommGrpCat.{w} V).map
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left))
          ((fwdFunctor J d.left d.right d.hom U V).map f))) s
    have hcar2 : ∀ (s : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W.unop))),
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f).toIso.hom.hom.hom.app
            (op (V.iteratedSliceForward.obj W.unop))
            ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W.unop)) s)
          = (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              (f.toIso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W.unop)) s) := by
      intro s
      exact congrFun (congrArg (fun k => k.hom.app (op (V.iteratedSliceForward.obj W.unop)))
        (QuotientIso.pushforwardCarrierMap_toMap
          ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left) f)) s
    have step1 : fwdSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj y) W.unop
            ((Classical.choose (key y)).hom.hom.hom.app W
              (((QuotientObject.slicePushforward
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
                  (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).map
                ((fwdFunctor J d.left d.right d.hom U V).map f)).toIso.hom.hom.hom.app W
                ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                  ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                    (((J.over U).overPullback AddCommGrpCat.{w} V).map
                      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app W q))) =
        fwdSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj y) W.unop
            ((Classical.choose (key y)).hom.hom.hom.app (op W.unop)
              ((((fwdFunctor J d.left d.right d.hom U V).obj y).torsor.toMap
                ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                  (((J.over U).overPullback AddCommGrpCat.{w} V).map
                    ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W.unop)
                (((fwdFunctor J d.left d.right d.hom U V).map f).toIso.hom.hom.hom.app (op W.unop) q))) :=
      congrArg _ (congrArg _ (hcar1 q))
    have step2 : fwdSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj y) W.unop
            ((Classical.choose (key y)).hom.hom.hom.app (op W.unop)
              ((((fwdFunctor J d.left d.right d.hom U V).obj y).torsor.toMap
                ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                  (((J.over U).overPullback AddCommGrpCat.{w} V).map
                    ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W.unop)
                (((fwdFunctor J d.left d.right d.hom U V).map f).toIso.hom.hom.hom.app (op W.unop) q))) =
        (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              (fwdSection J d.left d.right d.hom U V y W.unop
                (((fwdFunctor J d.left d.right d.hom U V).map f).toIso.hom.hom.hom.app W q)) :=
      (Classical.choose_spec (key y)) W.unop _
    have step3 : (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              (fwdSection J d.left d.right d.hom U V y W.unop
                (((fwdFunctor J d.left d.right d.hom U V).map f).toIso.hom.hom.hom.app W q)) =
        (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              (f.toIso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W.unop))
                (fwdSection J d.left d.right d.hom U V x W.unop q)) :=
      congrArg _ (hf1 q)
    have step4 : (y.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
              ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              (f.toIso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W.unop))
                (fwdSection J d.left d.right d.hom U V x W.unop q)) =
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f).toIso.hom.hom.hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
                ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
                (op (V.iteratedSliceForward.obj W.unop))
                (fwdSection J d.left d.right d.hom U V x W.unop q)) :=
      (hcar2 _).symm
    have step5 : ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f).toIso.hom.hom.hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over V.left)).map
                ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
                (op (V.iteratedSliceForward.obj W.unop))
                (fwdSection J d.left d.right d.hom U V x W.unop q)) =
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f).toIso.hom.hom.hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              (fwdSection J e.left e.right e.hom U V
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W.unop
                ((Classical.choose (key x)).hom.hom.hom.app W
                  ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                      (((J.over U).overPullback AddCommGrpCat.{w} V).map
                        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app W q))) :=
      congrArg _ ((Classical.choose_spec (key x)) W.unop q).symm
    have step6 : ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f).toIso.hom.hom.hom.app
              (op (V.iteratedSliceForward.obj W.unop))
              (fwdSection J e.left e.right e.hom U V
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W.unop
                ((Classical.choose (key x)).hom.hom.hom.app W
                  ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                      (((J.over U).overPullback AddCommGrpCat.{w} V).map
                        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app W q))) =
        fwdSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj y) W.unop
            (((fwdFunctor J e.left e.right e.hom U V).map
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).map f)).toIso.hom.hom.hom.app W
              ((Classical.choose (key x)).hom.hom.hom.app W
                ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
                  ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                    (((J.over U).overPullback AddCommGrpCat.{w} V).map
                      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app W q))) :=
      (hf2 _).symm
    exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans step6))))
  · intro x W q
    have h := congrArg (fwdOfSection J e.left e.right e.hom U V
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W)
      ((Classical.choose_spec (key x)) W q)
    rwa [fwdOfSection_fwdSection] at h

/-- The fibre comparisons of `quotientPicard_slicePushforwardFibreIso` chosen at every `V`
over `U` at once: one family `θ` with the generator law at each `V`. -/
theorem quotientPicard_slicePushforwardFibreIsoFamily
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e) :
    ∃ θ : ∀ V : Over U, (fwdFunctor J d.left d.right d.hom U V) ⋙
          (QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) ⋙
          (fwdFunctor J e.left e.right e.hom U V),
      ∀ (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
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
              (fwdSection J d.left d.right d.hom U V x W q)) :=
  ⟨fun V => (quotientPicard_slicePushforwardFibreIso J U sq V).choose,
    fun V => (quotientPicard_slicePushforwardFibreIso J U sq V).choose_spec⟩

end HodgeAtoms.Stack
