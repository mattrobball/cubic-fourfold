module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vcomp_naturality_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_theta
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_naturality

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w


/-- The fibre comparison between forward slice transport and push-forward:
transporting to the slice site and then pushing forward along the restricted
square is naturally isomorphic to pushing forward and then transporting. The
comparison sends the generator `[q, 0]` to the transported generator. -/
theorem quotientPicard_overmapPushforwardFibreIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V) :
    ∃ θ : (overmapFunctor J f d.left d.right d.hom T) ⋙
          (QuotientObject.slicePushforward
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
            (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))) ⋙
          (overmapFunctor J f e.left e.right e.hom T),
      ∀ (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))) (W : Over T)
        (q : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj (op W)),
        (θ.hom.app x).toIso.hom.hom.hom.app (op W)
            ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W) q) =
          overmapOfSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W
            ((x.torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W))
              (overmapSection J f d.left d.right d.hom T x W q)) := by
  -- The pushed-forward group homomorphism for `sq.left` over `V.left` is the
  -- restricted group homomorphism over `V` on the slice site.
  have hφ : ((abelianSheafToGrpSheaf ((J.over V).over T)).map
        (((J.over V).overPullback AddCommGrpCat.{w} T).map
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left))) =
      ((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w} ((J.over V).over T)
        ((J.over U).over (Over.mk (T.hom ≫ f)))).map
        ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
          (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left)) := by
    rfl
  -- The torsor-level comparison at each `x`, with its generator formula.
  have key : ∀ x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f)),
      ∃ iso : (((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.map
            ((abelianSheafToGrpSheaf ((J.over V).over T)).map
              (((J.over V).overPullback AddCommGrpCat.{w} T).map
                ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))) ≅
          (((overmapFunctor J f e.left e.right e.hom T).obj
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).torsor),
        ∀ (W : Over T)
          (q : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj (op W)),
          overmapSection J f e.left e.right e.hom T
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W
              (iso.hom.hom.hom.app (op W)
                ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                  ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                    (((J.over V).overPullback AddCommGrpCat.{w} T).map
                      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W) q)) =
            (x.torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W))
              (overmapSection J f d.left d.right d.hom T x W q) := by
    intro x
    let e₁ : (((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf) ⟶
        ((overMapSliceForward f T).sheafPushforwardContinuous (Type w) ((J.over V).over T)
          ((J.over U).over (Over.mk (T.hom ≫ f)))).obj x.torsor.sheaf :=
      ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom (overmapSection J f d.left d.right d.hom T x W.unop)
          naturality := by
            intro X Y φ
            cases X with
            | op W =>
            cases Y with
            | op Z =>
              ext p
              exact overmapSection_map J f d.left d.right d.hom T x φ.unop p }
    let d₁ : ((((overmapFunctor J f e.left e.right e.hom T).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).torsor.sheaf)) ⟶
        ((overMapSliceForward f T).sheafPushforwardContinuous (Type w) ((J.over V).over T)
          ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          (x.torsor.map ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
            (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).sheaf :=
      ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom
            (overmapSection J f e.left e.right e.hom T
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W.unop)
          naturality := by
            intro X Y φ
            cases X with
            | op W =>
            cases Y with
            | op Z =>
              ext p
              exact overmapSection_map J f e.left e.right e.hom T
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)
                φ.unop p }
    let iso0 := x.torsor.mapRestrictComparison (overMapSliceForward f T)
      ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
        (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))
      (((overmapFunctor J f d.left d.right d.hom T).obj x).torsor :
        Sheaf.Torsor (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w}
          ((J.over V).over T) ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj (((J.over U).overPullback AddCommGrpCat (Over.mk (T.hom ≫ f))).obj d.left))))
      e₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj d.left).over T)) W).surjective g
        exact overmapSection_smul J f d.left d.right d.hom T x W.unop a.toAdd p)
      (((overmapFunctor J f e.left e.right e.hom T).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).torsor :
        Sheaf.Torsor (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w}
          ((J.over V).over T) ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj (((J.over U).overPullback AddCommGrpCat (Over.mk (T.hom ≫ f))).obj e.left))))
      d₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.left).over T)) W).surjective g
        exact overmapSection_smul J f e.left e.right e.hom T
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W.unop a.toAdd p)
    refine ⟨iso0, ?_⟩
    intro W q
    have h1 := x.torsor.mapRestrictComparison_hom_hom_comp (overMapSliceForward f T)
      ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
        (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))
      (((overmapFunctor J f d.left d.right d.hom T).obj x).torsor :
        Sheaf.Torsor (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w}
          ((J.over V).over T) ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj (((J.over U).overPullback AddCommGrpCat (Over.mk (T.hom ≫ f))).obj d.left))))
      e₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj d.left).over T)) W).surjective g
        exact overmapSection_smul J f d.left d.right d.hom T x W.unop a.toAdd p)
      (((overmapFunctor J f e.left e.right e.hom T).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).torsor :
        Sheaf.Torsor (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w}
          ((J.over V).over T) ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj (((J.over U).overPullback AddCommGrpCat (Over.mk (T.hom ≫ f))).obj e.left))))
      d₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.left).over T)) W).surjective g
        exact overmapSection_smul J f e.left e.right e.hom T
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W.unop a.toAdd p)
    have h2 := x.torsor.toMap_mapRestrictIso_hom (overMapSliceForward f T)
      ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
        (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))
      (((overmapFunctor J f d.left d.right d.hom T).obj x).torsor :
        Sheaf.Torsor (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w}
          ((J.over V).over T) ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
          ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj (((J.over U).overPullback AddCommGrpCat (Over.mk (T.hom ≫ f))).obj d.left))))
      e₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj d.left).over T)) W).surjective g
        exact overmapSection_smul J f d.left d.right d.hom T x W.unop a.toAdd p)
    have hhom : ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
          (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w} ((J.over V).over T)
            ((J.over U).over (Over.mk (T.hom ≫ f)))).map
            ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left)))) ≫
          iso0.hom.hom) ≫ d₁ =
        e₁ ≫ ((overMapSliceForward f T).sheafPushforwardContinuous (Type w) ((J.over V).over T)
          ((J.over U).over (Over.mk (T.hom ≫ f)))).map
          (x.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
            (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))) := by
      calc ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w} ((J.over V).over T)
                ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                  (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left)))) ≫
              iso0.hom.hom) ≫ d₁
          = ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w} ((J.over V).over T)
                ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                  (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left)))) ≫
              (iso0.hom.hom ≫ d₁)) := Category.assoc _ _ _
        _ = ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w} ((J.over V).over T)
                ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                  (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left)))) ≫
              (x.torsor.mapRestrictIso (overMapSliceForward f T)
                ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                  (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))
                (((overmapFunctor J f d.left d.right d.hom T).obj x).torsor :
                  Sheaf.Torsor (((overMapSliceForward f T).sheafPushforwardContinuous GrpCat.{w}
                    ((J.over V).over T) ((J.over U).over (Over.mk (T.hom ≫ f)))).obj
                    ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).obj (((J.over U).overPullback AddCommGrpCat (Over.mk (T.hom ≫ f))).obj d.left))))
                e₁ (by
        intro W g p
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj d.left).over T)) W).surjective g
        exact overmapSection_smul J f d.left d.right d.hom T x W.unop a.toAdd p)).hom.hom) := congrArg _ h1
        _ = e₁ ≫ ((overMapSliceForward f T).sheafPushforwardContinuous (Type w) ((J.over V).over T)
              ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (x.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))) := h2
    have hsec := congrFun (congrArg (fun f => f.hom.app (op W)) hhom) q
    exact hsec
  -- The map to `B` of a push-forward on a generator.
  have hgenPush : ∀ (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))) (W : Over T)
      (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))),
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x).toB
          ((overMapSliceForward f T).obj W)
          ((x.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
            (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
            (op ((overMapSliceForward f T).obj W)) p)
        = (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.right).hom.app
            (op ((overMapSliceForward f T).obj W)) (x.toB ((overMapSliceForward f T).obj W) p) := by
    intro x W p
    have hspec := (Classical.choose_spec (x.exists_unique_pushforward_toB
      (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left)
      (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.right)
      ((((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map_commSq (CommSq.mk sq.w.symm)).w)
      ((overMapSliceForward f T).obj W)
      ((x.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
        (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
        (op ((overMapSliceForward f T).obj W)) p))).1
    have h0 := hspec (𝟙 ((overMapSliceForward f T).obj W)) p 0 (by simp)
    show QuotientObject.pushforwardToB _ _ _ _ _ _ = _
    rw [QuotientObject.pushforwardToB_def]
    rw [op_id, CategoryTheory.Functor.map_id] at h0
    simp only [CategoryTheory.ConcreteCategory.id_apply, map_zero, add_zero] at h0
    exact h0
  -- Compatibility of the chosen torsor isomorphisms with the maps to `B`.
  have compat : ∀ (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))) (X : Over T)
      (p : ((QuotientObject.slicePushforward
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
          (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).obj
        ((overmapFunctor J f d.left d.right d.hom T).obj x)).torsor.sheaf.obj.obj (op X)),
      ((overmapFunctor J f e.left e.right e.hom T).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB X
          ((Classical.choose (key x)).hom.hom.hom.app (op X) p)
        = ((QuotientObject.slicePushforward
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
          (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).obj
        ((overmapFunctor J f d.left d.right d.hom T).obj x)).toB X p := by
    intro x X p
    have hex := ((overmapFunctor J f d.left d.right d.hom T).obj x).exists_unique_pushforward_toB
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left))
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right))
      ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
        (CommSq.mk (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq
          (CommSq.mk sq.w.symm)).w))).w)
      X p
    have hA : ∀ ⦃Y : Over T⦄ (g : Y ⟶ X)
        (q : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj (op Y))
        (ν : ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.left).over T)).obj.obj (op Y)),
        (((QuotientObject.slicePushforward
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
          (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).obj
        ((overmapFunctor J f d.left d.right d.hom T).obj x)).torsor.sheaf.obj.map g.op p =
          abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.left).over T)) (op Y)
              (Multiplicative.ofAdd ν) •
            ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op Y) q)) →
        (((J.overMapPullback AddCommGrpCat.{w} f).obj e.right).over T).obj.map g.op
            (((QuotientObject.slicePushforward
              ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
              ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
              (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).obj
            ((overmapFunctor J f d.left d.right d.hom T).obj x)).toB X p) =
          (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)).hom.app (op Y)
            (((overmapFunctor J f d.left d.right d.hom T).obj x).toB Y q) +
          (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((J.overMapPullback AddCommGrpCat.{w} f).map e.hom)).hom.app (op Y) ν := by
      intro Y g q ν hg
      have hspec := (Classical.choose_spec hex).1
      exact (congrArg ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.right).over T).obj.map g.op)
        (QuotientObject.pushforwardToB_def _ _ _ _ _ _)).trans (hspec g q ν hg)
    have hB : ∀ ⦃Y : Over T⦄ (g : Y ⟶ X)
        (q : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj (op Y))
        (ν : ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.left).over T)).obj.obj (op Y)),
        (((QuotientObject.slicePushforward
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
          (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).obj
        ((overmapFunctor J f d.left d.right d.hom T).obj x)).torsor.sheaf.obj.map g.op p =
          abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.left).over T)) (op Y)
              (Multiplicative.ofAdd ν) •
            ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op Y) q)) →
        (((J.overMapPullback AddCommGrpCat.{w} f).obj e.right).over T).obj.map g.op
            (((overmapFunctor J f e.left e.right e.hom T).obj
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB X
              ((Classical.choose (key x)).hom.hom.hom.app (op X) p)) =
          (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)).hom.app (op Y)
            (((overmapFunctor J f d.left d.right d.hom T).obj x).toB Y q) +
          (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((J.overMapPullback AddCommGrpCat.{w} f).map e.hom)).hom.app (op Y) ν := by
      intro Y g q ν hg
      have hFd : ((overmapFunctor J f d.left d.right d.hom T).obj x).toB Y q =
          x.toB ((overMapSliceForward f T).obj Y)
            (overmapSection J f d.left d.right d.hom T x Y q) := by
        nth_rewrite 1 [← overmapOfSection_overmapSection J f d.left d.right d.hom T x Y q]
        exact overmapFunctor_toB J f d.left d.right d.hom T x Y
          (overmapSection J f d.left d.right d.hom T x Y q)
      have hBobj : ((overmapFunctor J f e.left e.right e.hom T).obj
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB Y
            ((Classical.choose (key x)).hom.hom.hom.app (op Y)
              ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                  (((J.over V).overPullback AddCommGrpCat.{w} T).map
                    ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op Y) q)) =
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x).toB
            ((overMapSliceForward f T).obj Y)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj Y))
              (overmapSection J f d.left d.right d.hom T x Y q)) := by
        nth_rewrite 1 [← overmapOfSection_overmapSection J f e.left e.right e.hom T
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) Y
          ((Classical.choose (key x)).hom.hom.hom.app (op Y)
            ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op Y) q))]
        rw [overmapFunctor_toB]
        exact congrArg _
          ((Classical.choose_spec (key x)) Y q)
      calc (((J.overMapPullback AddCommGrpCat.{w} f).obj e.right).over T).obj.map g.op
              (((overmapFunctor J f e.left e.right e.hom T).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB X
                ((Classical.choose (key x)).hom.hom.hom.app (op X) p))
          = ((overmapFunctor J f e.left e.right e.hom T).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB Y
              ((((overmapFunctor J f e.left e.right e.hom T).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).torsor.sheaf.obj.map
                g.op) ((Classical.choose (key x)).hom.hom.hom.app (op X) p)) :=
            QuotientObject.toB_natural _ g _
        _ = ((overmapFunctor J f e.left e.right e.hom T).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB Y
              ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                ((((QuotientObject.slicePushforward
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
                  (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).obj
                ((overmapFunctor J f d.left d.right d.hom T).obj x)).torsor.sheaf.obj.map g.op) p)) :=
            congrArg _ (by
              have hnat : (Classical.choose (key x)).hom.hom.hom.app (op Y)
                    ((((QuotientObject.slicePushforward
                      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
                      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
                      (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).obj
                    ((overmapFunctor J f d.left d.right d.hom T).obj x)).torsor.sheaf.obj.map g.op) p) =
                  ((((overmapFunctor J f e.left e.right e.hom T).obj
                    ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).torsor.sheaf.obj.map
                    g.op) ((Classical.choose (key x)).hom.hom.hom.app (op X) p)) :=
                CategoryTheory.NatTrans.naturality_apply ((Classical.choose (key x)).hom.hom.hom) g.op p
              exact hnat.symm)
        _ = ((overmapFunctor J f e.left e.right e.hom T).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB Y
              ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                (abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.left).over T)) (op Y)
                    (Multiplicative.ofAdd ν) •
                  ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                      (((J.over V).overPullback AddCommGrpCat.{w} T).map
                        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op Y) q))) :=
            congrArg _ (congrArg _ hg)
        _ = ((overmapFunctor J f e.left e.right e.hom T).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB Y
              (abelianSheafToGrpSheafObjEquiv ((((J.overMapPullback AddCommGrpCat.{w} f).obj e.left).over T)) (op Y)
                  (Multiplicative.ofAdd ν) •
                ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                  ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                      (((J.over V).overPullback AddCommGrpCat.{w} T).map
                        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op Y) q))) :=
            congrArg _ ((Classical.choose (key x)).hom.map_smul (op Y) _ _)
        _ = (((J.over V).overPullback AddCommGrpCat.{w} T).map
                ((J.overMapPullback AddCommGrpCat.{w} f).map e.hom)).hom.app (op Y) ν +
              ((overmapFunctor J f e.left e.right e.hom T).obj
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB Y
                ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                  ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                      (((J.over V).overPullback AddCommGrpCat.{w} T).map
                        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op Y) q)) :=
            QuotientObject.equivariant _ Y ν _
        _ = (((J.over V).overPullback AddCommGrpCat.{w} T).map
                ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)).hom.app (op Y)
              (((overmapFunctor J f d.left d.right d.hom T).obj x).toB Y q) +
            (((J.over V).overPullback AddCommGrpCat.{w} T).map
                ((J.overMapPullback AddCommGrpCat.{w} f).map e.hom)).hom.app (op Y) ν := by
            have h2 : ((overmapFunctor J f e.left e.right e.hom T).obj
                  ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB Y
                  ((Classical.choose (key x)).hom.hom.hom.app (op Y)
                    ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                      ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                        (((J.over V).overPullback AddCommGrpCat.{w} T).map
                          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op Y) q)) =
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.right).hom.app
                  (op ((overMapSliceForward f T).obj Y))
                  (x.toB ((overMapSliceForward f T).obj Y)
                    (overmapSection J f d.left d.right d.hom T x Y q)) :=
              hBobj.trans (hgenPush x Y _)
            rw [h2, hFd]
            exact add_comm _ _
    exact hex.unique hB hA
  -- Compatibility for the inverse torsor isomorphisms.
  have compatInv : ∀ (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))) (X : Over T)
      (p : (((overmapFunctor J f e.left e.right e.hom T).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).torsor.sheaf.obj.obj
        (op X))),
      ((QuotientObject.slicePushforward
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
          (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).obj
        ((overmapFunctor J f d.left d.right d.hom T).obj x)).toB X
          ((Classical.choose (key x)).inv.hom.hom.app (op X) p)
        = ((overmapFunctor J f e.left e.right e.hom T).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toB X p := by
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
  · intro x y φ
    apply QuotientIso.ext
    apply Iso.ext
    apply CategoryTheory.Sheaf.Torsor.map_hom_ext
      (P := ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor)
      (φ := ((abelianSheafToGrpSheaf ((J.over V).over T)).map
        (((J.over V).overPullback AddCommGrpCat.{w} T).map
          ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left))))
    ext W q
    have hinj : Function.Injective (overmapSection J f e.left e.right e.hom T
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj y) W.unop) :=
      Function.LeftInverse.injective
        (fun p => overmapOfSection_overmapSection J f e.left e.right e.hom T
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj y) W.unop p)
    apply hinj
    have hf1 : ∀ (s : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj W),
        overmapSection J f d.left d.right d.hom T y W.unop
            (((overmapFunctor J f d.left d.right d.hom T).map φ).toIso.hom.hom.hom.app W s)
          = φ.toIso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W.unop))
              (overmapSection J f d.left d.right d.hom T x W.unop s) := by
      intro s
      have h := overmapFunctor_map_app J f d.left d.right d.hom T φ W.unop
        (overmapSection J f d.left d.right d.hom T x W.unop s)
      rw [overmapOfSection_overmapSection] at h
      have h2 := congrArg (overmapSection J f d.left d.right d.hom T y W.unop) h
      rwa [overmapSection_overmapOfSection] at h2
    have hf2 : ∀ (s : (((overmapFunctor J f e.left e.right e.hom T).obj
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).torsor.sheaf.obj.obj W)),
        overmapSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj y) W.unop
            (((overmapFunctor J f e.left e.right e.hom T).map
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ)).toIso.hom.hom.hom.app W s)
          = ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ).toIso.hom.hom.hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              (overmapSection J f e.left e.right e.hom T
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W.unop s) := by
      intro s
      have h := overmapFunctor_map_app J f e.left e.right e.hom T
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ) W.unop
        (overmapSection J f e.left e.right e.hom T
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W.unop s)
      rw [overmapOfSection_overmapSection] at h
      have h2 := congrArg (overmapSection J f e.left e.right e.hom T
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj y) W.unop) h
      rwa [overmapSection_overmapOfSection] at h2
    have hcar1 : ∀ (s : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj W),
        ((QuotientObject.slicePushforward
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
            (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).map
          ((overmapFunctor J f d.left d.right d.hom T).map φ)).toIso.hom.hom.hom.app W
            ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app W s)
          = ((((overmapFunctor J f d.left d.right d.hom T).obj y).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app W
              (((overmapFunctor J f d.left d.right d.hom T).map φ).toIso.hom.hom.hom.app W s)) := by
      intro s
      exact congrFun (congrArg (fun k => k.hom.app W)
        (QuotientIso.pushforwardCarrierMap_toMap
          (((J.over V).overPullback AddCommGrpCat.{w} T).map
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left))
          ((overmapFunctor J f d.left d.right d.hom T).map φ))) s
    have hcar2 : ∀ (s : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W.unop))),
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ).toIso.hom.hom.hom.app
            (op ((overMapSliceForward f T).obj W.unop))
            ((x.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W.unop)) s)
          = (y.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              (φ.toIso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W.unop)) s) := by
      intro s
      exact congrFun (congrArg (fun k => k.hom.app (op ((overMapSliceForward f T).obj W.unop)))
        (QuotientIso.pushforwardCarrierMap_toMap
          (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left) φ)) s
    have step1 : overmapSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj y) W.unop
            ((Classical.choose (key y)).hom.hom.hom.app W
              (((QuotientObject.slicePushforward
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
                  (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T).map
                ((overmapFunctor J f d.left d.right d.hom T).map φ)).toIso.hom.hom.hom.app W
                ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                  ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                    (((J.over V).overPullback AddCommGrpCat.{w} T).map
                      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app W q))) =
        overmapSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj y) W.unop
            ((Classical.choose (key y)).hom.hom.hom.app (op W.unop)
              ((((overmapFunctor J f d.left d.right d.hom T).obj y).torsor.toMap
                ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                  (((J.over V).overPullback AddCommGrpCat.{w} T).map
                    ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W.unop)
                (((overmapFunctor J f d.left d.right d.hom T).map φ).toIso.hom.hom.hom.app (op W.unop) q))) :=
      congrArg _ (congrArg _ (hcar1 q))
    have step2 : overmapSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj y) W.unop
            ((Classical.choose (key y)).hom.hom.hom.app (op W.unop)
              ((((overmapFunctor J f d.left d.right d.hom T).obj y).torsor.toMap
                ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                  (((J.over V).overPullback AddCommGrpCat.{w} T).map
                    ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W.unop)
                (((overmapFunctor J f d.left d.right d.hom T).map φ).toIso.hom.hom.hom.app (op W.unop) q))) =
        (y.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              (overmapSection J f d.left d.right d.hom T y W.unop
                (((overmapFunctor J f d.left d.right d.hom T).map φ).toIso.hom.hom.hom.app W q)) :=
      (Classical.choose_spec (key y)) W.unop _
    have step3 : (y.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              (overmapSection J f d.left d.right d.hom T y W.unop
                (((overmapFunctor J f d.left d.right d.hom T).map φ).toIso.hom.hom.hom.app W q)) =
        (y.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              (φ.toIso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W.unop))
                (overmapSection J f d.left d.right d.hom T x W.unop q)) :=
      congrArg _ (hf1 q)
    have step4 : (y.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
              (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              (φ.toIso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W.unop))
                (overmapSection J f d.left d.right d.hom T x W.unop q)) =
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ).toIso.hom.hom.hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              ((x.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
                (op ((overMapSliceForward f T).obj W.unop))
                (overmapSection J f d.left d.right d.hom T x W.unop q)) :=
      (hcar2 _).symm
    have step5 : ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ).toIso.hom.hom.hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              ((x.torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
                (op ((overMapSliceForward f T).obj W.unop))
                (overmapSection J f d.left d.right d.hom T x W.unop q)) =
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ).toIso.hom.hom.hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              (overmapSection J f e.left e.right e.hom T
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W.unop
                ((Classical.choose (key x)).hom.hom.hom.app W
                  ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                      (((J.over V).overPullback AddCommGrpCat.{w} T).map
                        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app W q))) :=
      congrArg _ ((Classical.choose_spec (key x)) W.unop q).symm
    have step6 : ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ).toIso.hom.hom.hom.app
              (op ((overMapSliceForward f T).obj W.unop))
              (overmapSection J f e.left e.right e.hom T
                ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W.unop
                ((Classical.choose (key x)).hom.hom.hom.app W
                  ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                    ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                      (((J.over V).overPullback AddCommGrpCat.{w} T).map
                        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app W q))) =
        overmapSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj y) W.unop
            (((overmapFunctor J f e.left e.right e.hom T).map
              ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).map φ)).toIso.hom.hom.hom.app W
              ((Classical.choose (key x)).hom.hom.hom.app W
                ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
                  ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                    (((J.over V).overPullback AddCommGrpCat.{w} T).map
                      ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app W q))) :=
      (hf2 _).symm
    exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans step6))))
  · intro x W q
    have h := congrArg (overmapOfSection J f e.left e.right e.hom T
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W)
      ((Classical.choose_spec (key x)) W q)
    rwa [overmapOfSection_overmapSection] at h

/-- The fibre comparisons of `quotientPicard_overmapPushforwardFibreIso` chosen at every `T`
over `V` at once: one family `θ`, where for each `T : Over V`, `θ T` is between
`overmapFunctor J f d.left d.right d.hom T` followed by `slicePushforward` of the
overMapPullback of `sq` at `T`, and `slicePushforward` of `sq` at `Over.mk (T.hom ≫ f)`
followed by `overmapFunctor J f e.left e.right e.hom T`, with the
`overmapSection`/`overmapOfSection` generator law at each `T`, for arrows `d` and `e` in
`Sheaf (J.over U) AddCommGrpCat.{w}` and `sq : d ⟶ e`. -/
theorem quotientPicard_overmapPushforwardFibreIsoFamily
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) :
    ∃ θ : ∀ T : Over V, (overmapFunctor J f d.left d.right d.hom T) ⋙
          (QuotientObject.slicePushforward
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
            (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))) ⋙
          (overmapFunctor J f e.left e.right e.hom T),
      ∀ (T : Over V) (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))) (W : Over T)
        (q : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ T).hom.app x).toIso.hom.hom.hom.app (op W)
            ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W) q) =
          overmapOfSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W
            ((x.torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W))
              (overmapSection J f d.left d.right d.hom T x W q)) :=
  ⟨fun T => (quotientPicard_overmapPushforwardFibreIso J f sq T).choose,
    fun T => (quotientPicard_overmapPushforwardFibreIso J f sq T).choose_spec⟩


end HodgeAtoms.Stack
