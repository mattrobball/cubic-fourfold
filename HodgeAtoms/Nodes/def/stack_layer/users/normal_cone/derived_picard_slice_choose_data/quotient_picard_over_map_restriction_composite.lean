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
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.cat_deconv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w


/-- Pullback along `(Over.map f).map g` then the overmap functor at `W₀` is isomorphic to
the overmap functor at `T` then pullback along `g : W₀ ⟶ T` in `Over V`; read off the
naturality isomorphism of the quotient stack overmap restriction through
`abelianQuotientStackOverMapRestriction_app_toFunctor`. -/
noncomputable def overmapNat {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (A B : Sheaf (J.over U) AddCommGrpCat.{w}) (d : A ⟶ B) {T W₀ : Over V} (g : W₀ ⟶ T) :
    QuotientObject.pullbackFunctor (J.over U) A B d ((Over.map f).map g) ⋙ overmapFunctor J f A B d W₀ ≅
      overmapFunctor J f A B d T ⋙ QuotientObject.pullbackFunctor (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A) ((J.overMapPullback AddCommGrpCat.{w} f).obj B) ((J.overMapPullback AddCommGrpCat.{w} f).map d) g :=
  catDeconj _ _
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f A B d T))
    (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f A B d W₀))
    ((abelianQuotientStackOverMapRestriction J f A B d).naturality g.op.toLoc)

/-- The naturality of the over-map restriction at `g.op.toLoc` (`g : W₀ ⟶ T` in `Over V`),
conjugated by the component identifications at `W₀` and at `T` to the `overmapNat`
comparison. -/
theorem overmapNat_naturality_spec {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (A B : Sheaf (J.over U) AddCommGrpCat.{w}) (d : A ⟶ B) {T W₀ : Over V} (g : W₀ ⟶ T) :
    (abelianQuotientStackOverMapRestriction J f A B d).naturality g.op.toLoc =
      eqToIso (congrArg (fun F => ((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B d)).map g.op.toLoc ≫ F)
        (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f A B d W₀))) ≪≫
      Cat.Hom.isoMk (overmapNat J f A B d g) ≪≫
      eqToIso (congrArg (fun F => F ≫ (abelianQuotientStack (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj A) ((J.overMapPullback AddCommGrpCat.{w} f).obj B)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d)).map g.op.toLoc)
        (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f A B d T)).symm) :=
  catDeconj_spec _ _ _ _ ((abelianQuotientStackOverMapRestriction J f A B d).naturality g.op.toLoc)

/-- The comparison `overmapNat` is the identity on underlying torsor sections, read through
forward transport. -/
theorem overmapNat_hom_apply {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (A B : Sheaf (J.over U) AddCommGrpCat.{w}) (d : A ⟶ B) {T W₀ : Over V} (g : W₀ ⟶ T)
    (x : sliceQuotientObjects (J.over U) A B d (Over.mk (T.hom ≫ f))) (W : Over W₀)
    (q : ((overmapFunctor J f A B d W₀).obj
      ((QuotientObject.pullbackFunctor (J.over U) A B d ((Over.map f).map g)).obj x)).torsor.sheaf.obj.obj (op W)) :
    overmapSection J f A B d T x ((Over.map g).obj W)
        (((overmapNat J f A B d g).hom.app x).toIso.hom.hom.hom.app (op W) q) =
      overmapSection J f A B d W₀ ((QuotientObject.pullbackFunctor (J.over U) A B d ((Over.map f).map g)).obj x) W
        q := by
  have hcast : (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A B d)).map
          (⟨g.op⟩ : (⟨op T⟩ : LocallyDiscrete (Over V)ᵒᵖ) ⟶ ⟨op W₀⟩) ≫
        (abelianQuotientStackOverMapRestriction J f A B d).app ⟨op W₀⟩).toFunctor =
      QuotientObject.pullbackFunctor (J.over U) A B d ((Over.map f).map g) ⋙
        overmapFunctor J f A B d W₀ :=
    congrArg₂ (· ⋙ ·) rfl (abelianQuotientStackOverMapRestriction_app_toFunctor J f A B d W₀)
  refine Eq.trans (Eq.trans ?_ (abelianQuotientStackOverMapRestriction_naturality_hom_apply J f A B d g x W
    (cast (congrArg (fun G => (G.obj x).torsor.sheaf.obj.obj (op W)) hcast.symm) q))) ?_
  · refine congrArg (overmapSection J f A B d T x ((Over.map g).obj W)) ?_
    rw [show overmapNat J f A B d g = catDeconj _ _
        (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f A B d T))
        (Cat.Hom.ext (abelianQuotientStackOverMapRestriction_app_toFunctor J f A B d W₀))
        ((abelianQuotientStackOverMapRestriction J f A B d).naturality g.op.toLoc) from rfl]
    erw [catDeconj_hom_app, ContractedProduct.comp_eval, ContractedProduct.comp_eval,
      quotient_eqToHom_apply, quotient_eqToHom_apply]
    congr
  · simp only [cast_cast]
    congr
theorem quotientPicard_overmapPushforward_restriction_generator
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e)
    (θ : ∀ T : Over V, (overmapFunctor J f d.left d.right d.hom T) ⋙
          (QuotientObject.slicePushforward
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
            (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))) ⋙
          (overmapFunctor J f e.left e.right e.hom T))
    (hθ : ∀ (T : Over V) (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f)))
        (W : Over T)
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
              (overmapSection J f d.left d.right d.hom T x W q)))
    (T W0 : Over V) (g : W0 ⟶ T)
    (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))) (W : Over W0)
    (q : ((overmapFunctor J f d.left d.right d.hom W0).obj
      ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.sheaf.obj.obj
      (op W)) :
    (QuotientObject.restrictionComparisonComponent sq.left sq.right sq.w.symm ((Over.map f).map g) x).hom.toIso.hom.hom.hom.app
        (op ((overMapSliceForward f W0).obj W))
        (overmapSection J f e.left e.right e.hom W0
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (W0.hom ≫ f))).obj
            ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)) W
          (((θ W0).hom.app
              ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)
            ).toIso.hom.hom.hom.app (op W)
              ((((overmapFunctor J f d.left d.right d.hom W0).obj
                  ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.toMap
                ((abelianSheafToGrpSheaf ((J.over V).over W0)).map
                  (((J.over V).overPullback AddCommGrpCat.{w} W0).map
                    ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W) q))) =
      overmapSection J f e.left e.right e.hom T
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)
        ((Over.map g).obj W)
        (((θ T).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj W))
          ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf ((J.over V).over T)).map
              (((J.over V).overPullback AddCommGrpCat.{w} T).map
                ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
              (op ((Over.map g).obj W))
            (overmapOfSection J f d.left d.right d.hom T x ((Over.map g).obj W)
              (overmapSection J f d.left d.right d.hom W0
                ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q)))) := by
  have hL : overmapSection J f e.left e.right e.hom W0
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (W0.hom ≫ f))).obj
          ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)) W
        (((θ W0).hom.app
            ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)
          ).toIso.hom.hom.hom.app (op W)
            ((((overmapFunctor J f d.left d.right d.hom W0).obj
                ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over W0)).map
                (((J.over V).overPullback AddCommGrpCat.{w} W0).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W) q)) =
      (((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x).torsor.toMap
        ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (W0.hom ≫ f)))).map
          (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (W0.hom ≫ f))).map sq.left))).hom.app
        (op ((overMapSliceForward f W0).obj W))
        (overmapSection J f d.left d.right d.hom W0
          ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q) := by
    rw [hθ W0 _ W q]
    exact overmapSection_overmapOfSection J f e.left e.right e.hom W0 _ W _
  have hβ : (QuotientObject.restrictionComparisonComponent sq.left sq.right sq.w.symm ((Over.map f).map g) x).hom.toIso.hom.hom.hom.app
        (op ((overMapSliceForward f W0).obj W))
        ((((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (W0.hom ≫ f)))).map
            (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (W0.hom ≫ f))).map sq.left))).hom.app
          (op ((overMapSliceForward f W0).obj W))
          (overmapSection J f d.left d.right d.hom W0
            ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q)) =
      (x.torsor.toMap
        ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
          (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
        (op ((overMapSliceForward f T).obj ((Over.map g).obj W)))
        (overmapSection J f d.left d.right d.hom W0
          ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q) := by
    have h := congrFun (congrArg (fun k => k.hom.app (op ((overMapSliceForward f W0).obj W)))
      (QuotientObject.restrictionComparisonComponent_toMap sq.left sq.right sq.w.symm ((Over.map f).map g) x))
      (overmapSection J f d.left d.right d.hom W0
        ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q)
    exact h.trans (by rfl)
  have hR : overmapSection J f e.left e.right e.hom T
        ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)
        ((Over.map g).obj W)
        (((θ T).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj W))
          ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
            ((abelianSheafToGrpSheaf ((J.over V).over T)).map
              (((J.over V).overPullback AddCommGrpCat.{w} T).map
                ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
              (op ((Over.map g).obj W))
            (overmapOfSection J f d.left d.right d.hom T x ((Over.map g).obj W)
              (overmapSection J f d.left d.right d.hom W0
                ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q)))) =
      (x.torsor.toMap
        ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
          (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
        (op ((overMapSliceForward f T).obj ((Over.map g).obj W)))
        (overmapSection J f d.left d.right d.hom W0
          ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q) := by
    rw [hθ T x ((Over.map g).obj W) _]
    exact (overmapSection_overmapOfSection J f e.left e.right e.hom T _ ((Over.map g).obj W) _).trans
      (congrArg (fun s => (x.torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
            (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
          (op ((overMapSliceForward f T).obj ((Over.map g).obj W))) s)
        (overmapSection_overmapOfSection J f d.left d.right d.hom T x ((Over.map g).obj W) _))
  exact (congrArg (fun s => (QuotientObject.restrictionComparisonComponent sq.left sq.right sq.w.symm ((Over.map f).map g) x).hom.toIso.hom.hom.hom.app
      (op ((overMapSliceForward f W0).obj W)) s) hL).trans (hβ.trans hR.symm)


/-- Let (C, J) be a site with objects in universe u and morphisms in universe v, with weak
sheafification for sets in universe w inverting exactly the locally bijective maps on the slices
and iterated slices, and fix f : V ⟶ U in C. Let d and e be arrows of sheaves of abelian groups
in universe w on the slice site `J.over U`, and let sq : d ⟶ e be a morphism of arrows. For each
`T : Over V`, write `Od_T` for the overmap functor for d at T, `Oe_T` for the overmap functor for
e at T, `Pf_T` for the slice push-forward for the f-pullback of sq at T at the site `J.over V`,
and `Pu_T` for the slice push-forward for sq at `Over.mk (T.hom ≫ f)` at the site `J.over U`. Let
θ be a family over all `T : Over V` of isomorphisms `θ_T : Od_T followed by Pf_T ≅ Pu_T followed
by Oe_T`, satisfying the generator law hθ: for every `T : Over V`, every
`x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))`, every
`W : Over T`, and every section q of the torsor of `Od_T(x)` at W, `θ_T` at x sends the generator
pushed from q along the f-pullback of sq.left at `J.over V` over T to the transported pushed
generator obtained from the overmap section for d at T, x, W applied to q, pushed along sq.left
at `J.over U` over `Over.mk (T.hom ≫ f)`, transported through the forward slice transport, and
read back through `overmapOfSection` for e at T at `Pu_T(x)` and W. For all `T W₀ : Over V`, let
g : W₀ ⟶ T be a morphism in `Over V` and let
`x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))`. Then `θ_{W₀}` at
the pullback of x along `(Over.map f).map g` at `J.over U` for d, followed by `Oe_{W₀}` applied to
the restriction pullback comparison for sq along `(Over.map f).map g` at the site `J.over U` at x,
followed by the overmapNat comparison for e along g at `Pu_T(x)`, equals `Pf_{W₀}` applied to the
overmapNat comparison for d along g at x, followed by the restriction pullback comparison for the
f-pullback of sq along g at the site `J.over V` at `Od_T(x)`, followed by pullback along g at
`J.over V` for the f-pullback of e applied to `θ_T` at x. -/
theorem overmap_generator_square {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e)
    (θ : ∀ T : Over V, (overmapFunctor J f d.left d.right d.hom T) ⋙
          (QuotientObject.slicePushforward
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
            (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))) ⋙
          (overmapFunctor J f e.left e.right e.hom T))
    (hθ : ∀ (T : Over V) (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f)))
        (W : Over T)
        (q : ((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ T).hom.app x).toIso.hom.hom.hom.app (op W)
            ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf (((J.over V).over T))).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W) q) =
          overmapOfSection J f e.left e.right e.hom T
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W
            ((x.torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over (Over.mk (T.hom ≫ f)))).map
                (((J.over U).overPullback AddCommGrpCat.{w} (Over.mk (T.hom ≫ f))).map sq.left))).hom.app
              (op ((overMapSliceForward f T).obj W))
              (overmapSection J f d.left d.right d.hom T x W q)))
    {T W₀ : Over V} (g : W₀ ⟶ T) (x : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (T.hom ≫ f))) :
    (θ W₀).hom.app ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) ≫
        (overmapFunctor J f e.left e.right e.hom W₀).map
          ((QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm ((Over.map f).map g)).hom.app x) ≫
        (overmapNat J f e.left e.right e.hom g).hom.app
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) =
      (QuotientObject.slicePushforward
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
            (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) W₀).map
          ((overmapNat J f d.left d.right d.hom g).hom.app x) ≫
        (QuotientObject.restrictionPullbackComparison
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
            ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
            (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w)
            g).hom.app
          ((overmapFunctor J f d.left d.right d.hom T).obj x) ≫
        (QuotientObject.pullbackFunctor (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj e.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj e.right) ((J.overMapPullback AddCommGrpCat.{w} f).map e.hom) g).map ((θ T).hom.app x) := by
  apply QuotientIso.ext
  apply Iso.ext
  refine Sheaf.Torsor.map_hom_ext (φ := (abelianSheafToGrpSheaf (((J.over V).over W₀))).map
      (((J.over V).overPullback AddCommGrpCat.{w} W₀).map
        ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))
    (P := ((overmapFunctor J f d.left d.right d.hom W₀).obj
      ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor) ?_
  ext ⟨W⟩ q
  -- The route through `θ_{W₀}`, read through forward transport over `V`.
  have hL : overmapSection J f e.left e.right e.hom T ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) ((Over.map g).obj W)
      (((θ W₀).hom.app ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) ≫
          (overmapFunctor J f e.left e.right e.hom W₀).map
            ((QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm ((Over.map f).map g)).hom.app x) ≫
          (overmapNat J f e.left e.right e.hom g).hom.app ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x)).toIso.hom.hom.hom.app (op W)
        ((((overmapFunctor J f d.left d.right d.hom W₀).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
          (op W) q)) =
      (QuotientObject.restrictionComparisonComponent sq.left sq.right sq.w.symm ((Over.map f).map g)
          x).hom.toIso.hom.hom.hom.app (op ((overMapSliceForward f W₀).obj W))
        (overmapSection J f e.left e.right e.hom W₀ ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (W₀.hom ≫ f))).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)) W
          (((θ W₀).hom.app ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).toIso.hom.hom.hom.app (op W)
            ((((overmapFunctor J f d.left d.right d.hom W₀).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
              (op W) q))) := by
    erw [ContractedProduct.comp_eval, ContractedProduct.comp_eval]
    have s2 := overmapFunctor_map_app J f e.left e.right e.hom W₀
      ((QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm ((Over.map f).map g)).hom.app x) W
      (overmapSection J f e.left e.right e.hom W₀ ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (W₀.hom ≫ f))).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)) W
        (((θ W₀).hom.app ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).toIso.hom.hom.hom.app (op W)
          ((((overmapFunctor J f d.left d.right d.hom W₀).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
            (op W) q)))
    refine (overmapNat_hom_apply J f e.left e.right e.hom g
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) W _).trans ?_
    refine (congrArg (overmapSection J f e.left e.right e.hom W₀ _ W)
      ((congrArg (fun s => ((overmapFunctor J f e.left e.right e.hom W₀).map
          ((QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm ((Over.map f).map g)).hom.app x)).toIso.hom.hom.hom.app (op W) s)
        (overmapOfSection_overmapSection J f e.left e.right e.hom W₀ ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (W₀.hom ≫ f))).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)) W
          (((θ W₀).hom.app ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).toIso.hom.hom.hom.app (op W)
          ((((overmapFunctor J f d.left d.right d.hom W₀).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
            (op W) q))).symm).trans s2)).trans ?_
    exact overmapSection_overmapOfSection J f e.left e.right e.hom W₀ _ W _
  -- The comparison for `d` sends `q` to the transported section over `V`.
  have hb : ((overmapNat J f d.left d.right d.hom g).hom.app x).toIso.hom.hom.hom.app (op W) q =
      overmapOfSection J f d.left d.right d.hom T x ((Over.map g).obj W)
        (overmapSection J f d.left d.right d.hom W₀ ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q) := by
    rw [← overmapNat_hom_apply J f d.left d.right d.hom g x W q]
    exact (overmapOfSection_overmapSection J f d.left d.right d.hom T x ((Over.map g).obj W) _).symm
  -- Push-forward on `C/U` sends generators to generators.
  have ha : ((QuotientObject.slicePushforward ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left) ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right) (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) W₀).map
        ((overmapNat J f d.left d.right d.hom g).hom.app x)).toIso.hom.hom.hom.app (op W)
        ((((overmapFunctor J f d.left d.right d.hom W₀).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
          (op W) q) =
      ((((QuotientObject.pullbackFunctor (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) g).obj
          ((overmapFunctor J f d.left d.right d.hom T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W)
        (((overmapNat J f d.left d.right d.hom g).hom.app x).toIso.hom.hom.hom.app (op W) q)) :=
    congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientIso.pushforwardCarrierMap_toMap
        (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left))
        ((overmapNat J f d.left d.right d.hom g).hom.app x))) q
  -- The restriction comparison on `C/U` sends generators to restricted generators.
  have hc : ((QuotientObject.restrictionPullbackComparison ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left) ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right) (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) g).hom.app
        ((overmapFunctor J f d.left d.right d.hom T).obj x)).toIso.hom.hom.hom.app (op W)
        ((((QuotientObject.pullbackFunctor (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) g).obj
          ((overmapFunctor J f d.left d.right d.hom T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W)
          (overmapOfSection J f d.left d.right d.hom T x ((Over.map g).obj W)
            (overmapSection J f d.left d.right d.hom W₀ ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q))) =
      (((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over T))).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op ((Over.map g).obj W))
        (overmapOfSection J f d.left d.right d.hom T x ((Over.map g).obj W)
          (overmapSection J f d.left d.right d.hom W₀ ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q)) :=
    (congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientObject.restrictionComparisonComponent_toMap ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left) ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right) (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) g
        ((overmapFunctor J f d.left d.right d.hom T).obj x)))
      (overmapOfSection J f d.left d.right d.hom T x ((Over.map g).obj W)
        (overmapSection J f d.left d.right d.hom W₀ ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q))).trans (by rfl)
  -- The route through `θ_V`, read through forward transport over `V`.
  have hR : overmapSection J f e.left e.right e.hom T ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) ((Over.map g).obj W)
      (((QuotientObject.slicePushforward ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left) ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right) (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) W₀).map
          ((overmapNat J f d.left d.right d.hom g).hom.app x) ≫
        (QuotientObject.restrictionPullbackComparison ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left) ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right) (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) g).hom.app
          ((overmapFunctor J f d.left d.right d.hom T).obj x) ≫
        (QuotientObject.pullbackFunctor (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj e.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj e.right) ((J.overMapPullback AddCommGrpCat.{w} f).map e.hom) g).map
            ((θ T).hom.app x)).toIso.hom.hom.hom.app (op W)
        ((((overmapFunctor J f d.left d.right d.hom W₀).obj ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
          (op W) q)) =
      overmapSection J f e.left e.right e.hom T ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) ((Over.map g).obj W)
        (((θ T).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj W))
          ((((overmapFunctor J f d.left d.right d.hom T).obj x).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over T))).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app
            (op ((Over.map g).obj W))
            (overmapOfSection J f d.left d.right d.hom T x ((Over.map g).obj W)
              (overmapSection J f d.left d.right d.hom W₀ ((QuotientObject.pullbackFunctor (J.over U) d.left d.right d.hom ((Over.map f).map g)).obj x) W q)))) := by
    erw [ContractedProduct.comp_eval, ContractedProduct.comp_eval]
    refine congrArg (overmapSection J f e.left e.right e.hom T ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) ((Over.map g).obj W)) ?_
    have hab := ha.trans (congrArg (fun s => ((((QuotientObject.pullbackFunctor (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) g).obj
        ((overmapFunctor J f d.left d.right d.hom T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf (((J.over V).over W₀))).map (((J.over V).overPullback AddCommGrpCat.{w} W₀).map ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)))).hom.app (op W) s)) hb)
    exact congrArg (fun s => ((θ T).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj W)) s)
      ((congrArg (fun s => ((QuotientObject.restrictionPullbackComparison ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left) ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right) (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) g).hom.app
        ((overmapFunctor J f d.left d.right d.hom T).obj x)).toIso.hom.hom.hom.app (op W) s) hab).trans hc)
  have key := congrArg (overmapOfSection J f e.left e.right e.hom T ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) ((Over.map g).obj W))
    (hL.trans ((quotientPicard_overmapPushforward_restriction_generator J f sq θ hθ T W₀ g x W
      q).trans hR.symm))
  exact (overmapOfSection_overmapSection J f e.left e.right e.hom T ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) ((Over.map g).obj W) _).symm.trans
    (key.trans (overmapOfSection_overmapSection J f e.left e.right e.hom T ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))).obj x) ((Over.map g).obj W) _))


end HodgeAtoms.Stack
