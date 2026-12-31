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

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w



/-- The left composite in `quotientPicard_overmapNaturalityMonoidal`: for
every arrow `d` of sheaves of abelian groups in universe `w` on `J.over U`,
every `X Y` in `LocallyDiscrete (Over V)ᵒᵖ` and `φ : X ⟶ Y`, with the
monoidal/symmetric and restriction structures from
`PicardStackDiagram.ofArrow` (reindexed along `(Over.map f).op` on `J.over U`,
and for the pullback of `d` along `f` on `J.over V`) and
`quotientPicardRestriction`, and the braided structures chosen by
`Classical.choose` from `quotientPicard_overmapBraided` at `X.as.unop` and
`Y.as.unop`, for every `a b` in the fibre at `X` of
`(Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left
d.right d.hom)`, every `W` over `Y.as.unop`, and sections `p q` over `W` of
the images of `a b` under
`((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U)
d.left d.right d.hom)).map φ).toFunctor ⋙
(abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor`,
after forward transport to the source slice, the image under the tensorator
of that composite functor followed by naturality at `a ⊗ b`, applied at `W`
to the contracted product on `J.over V` at `Y.as.unop`, is the contracted
product on `J.over U` of the forward transports of the naturality images
of `p` and `q`. -/
theorem quotientPicard_overmapNaturalityMonoidal_lhs
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    {X Y : LocallyDiscrete (Over V)ᵒᵖ} (φ : X ⟶ Y) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal X
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal Y
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal X
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal Y
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric X
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric Y
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric X
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric Y
    letI : (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor.Monoidal :=
      PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) d) φ
    letI : ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.Monoidal :=
      quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d) φ
    letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)
    letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)
    letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.LaxMonoidal :=
      (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)).toMonoidal.toLaxMonoidal
    letI : (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor)).LaxMonoidal := by infer_instance
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op X.as.unop⟩
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op Y.as.unop⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op X.as.unop⟩
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op Y.as.unop⟩
    ∀ (a b : ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).obj X))
      (W : Over (Over.mk Y.as.unop.hom))
      (p : ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a).torsor.sheaf.obj.obj (op W))
      (q : ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b).torsor.sheaf.obj.obj (op W)),
      overmapSection J f d.left d.right d.hom X.as.unop (a ⊗ b) ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) (((Functor.LaxMonoidal.μ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor) a b ≫ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app (a ⊗ b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)))) =
        quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f)) a b
      ((overMapSliceForward f X.as.unop).obj ((Over.map φ.as.unop).obj W))
      (overmapSection J f d.left d.right d.hom X.as.unop a ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p)))
      (overmapSection J f d.left d.right d.hom X.as.unop b ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q))) := by
  intro a b W p q
  letI : MonoidalCategory
      (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
    ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal X
  letI : MonoidalCategory
      (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
    ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal Y
  letI : MonoidalCategory
      ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal X
  letI : MonoidalCategory
      ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal Y
  letI : SymmetricCategory
      (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
    ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric X
  letI : SymmetricCategory
      (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
    ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric Y
  letI : SymmetricCategory
      ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric X
  letI : SymmetricCategory
      ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric Y
  letI : (((Over.map f).op.toPseudofunctor.comp
      (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor.Monoidal :=
    PicardStackDiagram.reindexTransition (Over.map f).op
      (quotientPicardRestriction (J.over U) d) φ
  letI : ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
      ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.Monoidal :=
    quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d) φ
  letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)
  letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)
  letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.LaxMonoidal :=
    (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)).toMonoidal.toLaxMonoidal
  letI : (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor)).LaxMonoidal := by infer_instance
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) d).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) d).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op X.as.unop⟩
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op Y.as.unop⟩
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) d).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) d).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op X.as.unop⟩
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op Y.as.unop⟩
  have cast_self : ∀ {α β : Type w} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    intro α β h x
    cases h
    rfl
  have app_comp : ∀ {a' b' c' : sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop} (φ : a' ⟶ b') (ψ : b' ⟶ c')
      (s : a'.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) s =
        (ψ.toIso.hom.hom.hom.app (op W)) ((φ.toIso.hom.hom.hom.app (op W)) s) := by
    intro a' b' c' φ ψ s
    rfl
  have cast_mapSY : ∀ {F G : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f)) ⥤
        sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop}
      (h : F = G) {a' b' : sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))}
      (φ : a' ⟶ b') (s : (G.obj a').torsor.sheaf.obj.obj (op W)),
      cast (congrArg (fun H => (H.obj b').torsor.sheaf.obj.obj (op W)) h).symm
          (((G.map φ).toIso.hom.hom.hom.app (op W)) s)
        = ((F.map φ).toIso.hom.hom.hom.app (op W))
          (cast (congrArg (fun H => (H.obj a').torsor.sheaf.obj.obj (op W)) h.symm) s) := by
    intro F G h a' b' φ s
    cases h
    rfl
  have hμF : (Functor.LaxMonoidal.μ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor) a b)
      = (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)) ≫ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.map (Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b) :=
    CategoryTheory.Functor.LaxMonoidal.comp_μ _ _ _ _
  have h2 := abelianQuotientStackOverMapRestriction_app_mu_apply J f d.left d.right d.hom Y.as.unop
    (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)
    (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W p q
  have h5 : (((Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b)).toIso.hom.hom.hom.app (op ((overMapSliceForward f Y.as.unop).obj W)) (quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f)) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) ((overMapSliceForward f Y.as.unop).obj W) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) p)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) q)))) = (quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f)) a b ((Over.map ((Over.map f).map φ.as.unop)).obj ((overMapSliceForward f Y.as.unop).obj W)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) p)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) q))) := by
    have hQ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure (J.over U) d.left d.right d.hom)))).2 ((Over.map f).map φ.as.unop)
    simp only [quotientPicardSection_eq_choose]
    exact Classical.choose_spec hQ a b _ _ _
  have hμF_chain : (((Functor.LaxMonoidal.μ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor) a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)) = (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))).symm (overmapOfSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b)) W (quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f)) a b ((Over.map ((Over.map f).map φ.as.unop)).obj ((overMapSliceForward f Y.as.unop).obj W)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) p)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) q))))) := by
    calc (((Functor.LaxMonoidal.μ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor) a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q))
        = (((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.map (Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b))).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b))).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q))) := by
          rw [hμF]
          exact app_comp _ _ _
      _ = (((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.map (Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b))).toIso.hom.hom.hom.app (op W) (cast (congrArg (fun H => (H.obj ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) ⊗ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))).symm (overmapOfSection J f d.left d.right d.hom Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) ⊗ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)) W (quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f)) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) ((overMapSliceForward f Y.as.unop).obj W) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) p)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) q)))))) := by
          exact congrArg (fun s => ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.map (Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b)).toIso.hom.hom.hom.app (op W)) s) h2
      _ = (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))).symm ((((overmapFunctor J f d.left d.right d.hom Y.as.unop).map (Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b))).toIso.hom.hom.hom.app (op W) (overmapOfSection J f d.left d.right d.hom Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) ⊗ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)) W (quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f)) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) ((overMapSliceForward f Y.as.unop).obj W) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) p)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) q)))))) := by
          exact (cast_mapSY ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop)) (Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b) _).symm
      _ = (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))).symm (overmapOfSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b)) W (((Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b)).toIso.hom.hom.hom.app (op ((overMapSliceForward f Y.as.unop).obj W)) (quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f)) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) ((overMapSliceForward f Y.as.unop).obj W) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) p)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) q)))))) := by
          exact congrArg _ (overmapFunctor_map_app J f d.left d.right d.hom Y.as.unop
            (Functor.LaxMonoidal.μ ((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor a b) W _)
      _ = (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))).symm (overmapOfSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b)) W (quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f)) a b ((Over.map ((Over.map f).map φ.as.unop)).obj ((overMapSliceForward f Y.as.unop).obj W)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) p)) (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) q))))) := by
          exact congrArg _ (congrArg (overmapOfSection J f d.left d.right d.hom Y.as.unop
            (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b)) W) h5)
  have hτa : (overmapSection J f d.left d.right d.hom X.as.unop a ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) (((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a)).toIso.hom.hom.hom.app (op W) p))) = (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj a)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) p)) :=
    abelianQuotientStackOverMapRestriction_naturality_hom_apply J f d.left d.right d.hom φ.as.unop a W p
  have hτb : (overmapSection J f d.left d.right d.hom X.as.unop b ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) (((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b)).toIso.hom.hom.hom.app (op W) q))) = (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj b)).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) q)) :=
    abelianQuotientStackOverMapRestriction_naturality_hom_apply J f d.left d.right d.hom φ.as.unop b W q
  have step12 : (overmapSection J f d.left d.right d.hom X.as.unop (a ⊗ b) ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((Functor.LaxMonoidal.μ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor) a b) ≫ (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app (a ⊗ b)))).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)))) = (overmapSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b)) W (cast (congrArg (fun H => (H.obj (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b))).torsor.sheaf.obj.obj (op W)) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom Y.as.unop))) (((Functor.LaxMonoidal.μ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor) a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)))) := by
    refine Eq.trans (b := (overmapSection J f d.left d.right d.hom X.as.unop (a ⊗ b) ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) (abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop)) (((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app (a ⊗ b))).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor) a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)))))) ?_ ?_
    · exact congrArg (fun s : (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W)) => overmapSection J f d.left d.right d.hom X.as.unop (a ⊗ b) ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) (abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop)) s)) (app_comp (Functor.LaxMonoidal.μ (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor) a b) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app (a ⊗ b)) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) ((((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q))
    · exact abelianQuotientStackOverMapRestriction_naturality_hom_apply J f d.left d.right d.hom
        φ.as.unop (a ⊗ b) W _
  refine Eq.trans step12 ?_
  rw [hμF_chain, cast_self]
  refine Eq.trans (overmapSection_overmapOfSection J f d.left d.right d.hom Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom))).map φ).toFunctor.obj (a ⊗ b)) W _) ?_
  simp only [← hτa, ← hτb]
  rfl



/-- For every arrow `d` of sheaves of abelian groups in universe `w` on
`J.over U`, pulled back along `f`, every `X Y` in `LocallyDiscrete (Over V)ᵒᵖ`
and `φ : X ⟶ Y`, with the monoidal structures from
`PicardStackDiagram.ofArrow (J.over V) (mapArrow.obj d)` and restriction
structure `quotientPicardRestriction (J.over V) (mapArrow.obj d) φ`: for
every `x y` over `X.as.unop`, `W` over `Y.as.unop`, and sections `p q` at
`(Over.map φ.as.unop).obj W`, the tensorator of the restriction along
`φ.as.unop`, applied at `W` to the contracted product at `Y.as.unop` of the
restricted `x y`, is the contracted product at `X.as.unop` of `x y` at
`(Over.map φ.as.unop).obj W`. It is the `∀ g` clause of
`quotientPicardSection_spec` for the slice site `J.over V` at
`g = φ.as.unop`. -/
theorem overmapRestriction_mu_apply
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    {X Y : LocallyDiscrete (Over V)ᵒᵖ} (φ : X ⟶ Y) :
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal X
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal Y
    letI : ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.Monoidal :=
      quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d) φ
    ∀ (x y : sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop)
      (W : Over (Over.mk Y.as.unop.hom))
      (p : x.torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))),
      ((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor x y).toIso.hom.hom.hom.app
        (op W)
        (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop
          (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.obj x)
          (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.obj y) W p q))
      = quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop x y
          ((Over.map φ.as.unop).obj W) p q := by
  intro x y W p q
  have hQ := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (abelianQuotientStack_picardStructure (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
      ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom))))).2 φ.as.unop
  simp only [quotientPicardSection_eq_choose]
  exact Classical.choose_spec hQ x y W p q


/-- The right composite in `quotient_picard_slice_naturality_monoidal`, after
forward transport to the source slice, is the contracted product of the
forward transports of the naturality images: tensoring the naturality
images and then applying the tensorator of the composite restriction is
computed by the tensorator of the restriction along `f` on the slice
quotient, the contracted-product section law for tensor products of
morphisms, and the tensorator of the slice restriction at the source. -/
theorem quotientPicard_overmapNaturalityMonoidal_rhs
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    {X Y : LocallyDiscrete (Over V)ᵒᵖ} (φ : X ⟶ Y) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal X
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal Y
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal X
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal Y
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric X
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric Y
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric X
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric Y
    letI : (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor.Monoidal :=
      PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) d) φ
    letI : ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.Monoidal :=
      quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d) φ
    letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)
    letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)
    letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.LaxMonoidal :=
      (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)).toMonoidal.toLaxMonoidal
    letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.LaxMonoidal :=
      (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)).toMonoidal.toLaxMonoidal
    letI : ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor)).LaxMonoidal := by infer_instance
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op X.as.unop⟩
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op Y.as.unop⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op X.as.unop⟩
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op Y.as.unop⟩
    ∀ (a b : (((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X))
      (W : Over (Over.mk Y.as.unop.hom))
      (p : (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a).torsor.sheaf.obj.obj (op W))
      (q : (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b).torsor.sheaf.obj.obj (op W)),
      overmapSection J f d.left d.right d.hom X.as.unop (a ⊗ b) ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b) ≫ Functor.LaxMonoidal.μ (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor) a b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)))) =
        quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f)) a b
      ((overMapSliceForward f X.as.unop).obj ((Over.map φ.as.unop).obj W))
      (overmapSection J f d.left d.right d.hom X.as.unop a ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p)))
      (overmapSection J f d.left d.right d.hom X.as.unop b ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q))) := by
  intro a b W p q
  letI : MonoidalCategory
      (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
    ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal X
  letI : MonoidalCategory
      (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
    ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal Y
  letI : MonoidalCategory
      ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal X
  letI : MonoidalCategory
      ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal Y
  letI : SymmetricCategory
      (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
    ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric X
  letI : SymmetricCategory
      (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
    ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric Y
  letI : SymmetricCategory
      ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric X
  letI : SymmetricCategory
      ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric Y
  letI : (((Over.map f).op.toPseudofunctor.comp
      (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor.Monoidal :=
    PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) d) φ
  letI : ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.Monoidal :=
    quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d) φ
  letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)
  letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)
  letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.LaxMonoidal :=
    (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)).toMonoidal.toLaxMonoidal
  letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.LaxMonoidal :=
    (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)).toMonoidal.toLaxMonoidal
  letI : ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor)).LaxMonoidal := by infer_instance
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) d).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
  letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) d).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op X.as.unop⟩
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op Y.as.unop⟩
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) d).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
  letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
    (PicardStackDiagram.ofArrow (J.over U) d).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op X.as.unop⟩
  letI : SymmetricCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
    (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op Y.as.unop⟩
  have cast_self : ∀ {α β : Type w} (h : α = β) (x : β), cast h (cast h.symm x) = x := by
    intro α β h x
    cases h
    rfl
  have app_comp : ∀ {a' b' c' : sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop} (φ : a' ⟶ b') (ψ : b' ⟶ c')
      (s : a'.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) s =
        (ψ.toIso.hom.hom.hom.app (op W)) ((φ.toIso.hom.hom.hom.app (op W)) s) := by
    intro a' b' c' φ ψ s
    rfl
  have hμcomp : (Functor.LaxMonoidal.μ (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor) a b)
      = (Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b)) ≫ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b) :=
    CategoryTheory.Functor.LaxMonoidal.comp_μ _ _ _ _
  have hT : ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q))
      = quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor).obj a) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor).obj b) W ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q) := by
    have hspec := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (abelianQuotientStack_picardStructure (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom))))).1 Y.as.unop
    simp only [quotientPicardSection_eq_choose]
    exact hspec.2.2.2.2.2.2.2.2 _ _ _ _ _
  have hR : ((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor).obj a) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor).obj b) W ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)))
      = quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b) ((Over.map φ.as.unop).obj W) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q) := by
    exact overmapRestriction_mu_apply J f d φ (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b) W ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)
  have hM : ∀ s : ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) ⊗ (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b)).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W)),
      (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) s =
        ((Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b).toIso.hom.hom.hom.app (op ((Over.map φ.as.unop).obj W))) s := by
    intro s
    have h := QuotientObject.pullbackFunctor_map_hom (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
      ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) φ.as.unop
      (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b)
    exact congrFun (congrArg (fun ψ => ψ.hom.app (op W)) h) s
  have hS := abelianQuotientStackOverMapRestriction_app_mu_apply J f d.left d.right d.hom X.as.unop a b ((Over.map φ.as.unop).obj W)
    ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p)
    ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)
  have step1 : ((((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b) ≫ Functor.LaxMonoidal.μ (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor) a b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)))
      = (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W)) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q))) := by
    rw [hμcomp]
    exact app_comp _ _ _
  have step2 : (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W)) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)))
      = (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W)) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor).obj a) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor).obj b) W ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q))) := by
    rw [hT]
  have step3 : (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (((Functor.LaxMonoidal.μ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b)).toIso.hom.hom.hom.app (op W)) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor).obj a) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor).obj b) W ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)))
      = (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b) ((Over.map φ.as.unop).obj W) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)) := by
    rw [hR]
  have step4 : (((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.map (Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b)).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b) ((Over.map φ.as.unop).obj W) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q))
      = ((Functor.LaxMonoidal.μ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor a b).toIso.hom.hom.hom.app (op ((Over.map φ.as.unop).obj W))) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj a) (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.obj b) ((Over.map φ.as.unop).obj W) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)) :=
    hM _
  have h_inner := step1.trans (step2.trans (step3.trans (step4.trans hS)))
  have hcast : cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a ⊗ₘ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b) ≫ Functor.LaxMonoidal.μ (((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor) a b).toIso.hom.hom.hom.app (op W) (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj a) (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor).obj b) W p q)))
      = overmapOfSection J f d.left d.right d.hom X.as.unop (a ⊗ b) ((Over.map φ.as.unop).obj W) (quotientPicardSection (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f)) a b ((overMapSliceForward f X.as.unop).obj ((Over.map φ.as.unop).obj W)) (overmapSection J f d.left d.right d.hom X.as.unop a ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app a).toIso.hom.hom.hom.app (op W) p))) (overmapSection J f d.left d.right d.hom X.as.unop b ((Over.map φ.as.unop).obj W) (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op ((Over.map φ.as.unop).obj W))) ((abelianQuotientStackOverMapRestriction_app_toFunctor J f d.left d.right d.hom X.as.unop))) ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans.app b).toIso.hom.hom.hom.app (op W) q)))) := by
    rw [h_inner]
    exact cast_self _ _
  exact (congrArg _ hcast).trans (overmapSection_overmapOfSection J f d.left d.right d.hom X.as.unop (a ⊗ b) ((Over.map φ.as.unop).obj W) _)



/-- Two morphisms out of a contracted product in a restricted quotient fibre
agree when they agree on every contracted-product section: torsor sections
exist locally (the torsors cover the top sieve), contracted-product sections
are locally jointly surjective, and torsor maps are separated and
equivariant. -/
theorem quotientPicard_overmapTensorHomExt
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V) :
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
          ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op T⟩
    ∀ {a b z : sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) T} {φ ψ : a ⊗ b ⟶ z},
      (∀ (W : Over T) (p : a.torsor.sheaf.obj.obj (op W))
        (q : b.torsor.sheaf.obj.obj (op W)),
        φ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
              ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) T a b W p q) =
          ψ.toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
              ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) T a b W p q)) →
      φ = ψ := by
  letI : MonoidalCategory
      (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
        ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) T) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op T⟩
  intro a b z φ ψ test
  have local_hom_ext : ∀ {a' b' : sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) T}
      {φ' ψ' : a' ⟶ b'}
      (S : ∀ W : Over T, Sieve W)
      (hS : ∀ W, S W ∈ ((J.over V).over T) W)
      (test' : ∀ {W Z : Over T} (k : Z ⟶ W), S W k →
        ∃ p : a'.torsor.sheaf.obj.obj (op Z),
          φ'.toIso.hom.hom.hom.app (op Z) p = ψ'.toIso.hom.hom.hom.app (op Z) p),
      φ' = ψ' := by
    intro a' b' φ' ψ' S hS test'
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X p
    apply (b'.torsor.sheaf.property.isSheafFor _ (hS X.unop)).isSeparatedFor.ext
    intro Z k hk
    change b'.torsor.sheaf.obj.map k.op (φ'.toIso.hom.hom.hom.app X p) =
      b'.torsor.sheaf.obj.map k.op (ψ'.toIso.hom.hom.hom.app X p)
    rw [← φ'.toIso.hom.hom.hom.naturality_apply, ← ψ'.toIso.hom.hom.hom.naturality_apply]
    obtain ⟨q, hq⟩ := test' k hk
    obtain ⟨a0, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
        (((J.overMapPullback AddCommGrpCat.{w} f).obj d.left).over T)).obj.obj (op Z))
      q (a'.torsor.sheaf.obj.map k.op p)
    change φ'.toIso.hom.hom.hom.app (op Z) q = ψ'.toIso.hom.hom.hom.app (op Z) q at hq
    rw [← ha, φ'.toIso.hom.map_smul, ψ'.toIso.hom.map_smul, hq]
  apply local_hom_ext (S := fun W =>
    Sieve.ofObjects (fun i : {i : Over T //
      Nonempty (a.torsor.sheaf.obj.obj (op i))} => i.val) W ⊓
    Sieve.ofObjects (fun i : {i : Over T //
      Nonempty (b.torsor.sheaf.obj.obj (op i))} => i.val) W)
  · intro W
    exact ((J.over V).over T).intersection_covering (a.torsor.coversTop W)
      (b.torsor.coversTop W)
  · rintro W Z k ⟨⟨⟨X1, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y2, ⟨q⟩⟩, ⟨j⟩⟩⟩
    exact ⟨quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right)
      ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) T a b Z
      (a.torsor.sheaf.obj.map i.op p) (b.torsor.sheaf.obj.map j.op q), test Z _ _⟩



/-- The naturality isomorphisms of the quotient stack slice restriction are
monoidal for the chosen braided fibre structures of
`quotient_picard_slice_braided` and the chosen strong monoidal restriction
functors: restricting a contracted product to a slice and then transporting is
transporting and then restricting. -/
theorem quotientPicard_overmapNaturalityMonoidal
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    {X Y : LocallyDiscrete (Over V)ᵒᵖ} (φ : X ⟶ Y) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal X
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal Y
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal X
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal Y
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric X
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric Y
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric X
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric Y
    letI : (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor.Monoidal :=
      PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) d) φ
    letI : ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.Monoidal :=
      quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d) φ
    letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)
    letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)
    letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.LaxMonoidal :=
      (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)).toMonoidal.toLaxMonoidal
    letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.LaxMonoidal :=
      (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)).toMonoidal.toLaxMonoidal
    letI : (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor)).LaxMonoidal := by infer_instance
    letI : ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor)).LaxMonoidal := by infer_instance
    NatTrans.IsMonoidal
      (show (((Over.map f).op.toPseudofunctor.comp
            (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙
            ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor ⟶
          ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙
            ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor
        from ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).naturality φ).hom.toNatTrans) := by
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal X
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).monoidal Y
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal X
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal Y
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj X) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric X
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) d.left d.right d.hom)).obj Y) :=
      ((PicardStackDiagram.ofArrow (J.over U) d).reindex (Over.map f).op).symmetric Y
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj X) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric X
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).obj Y) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric Y
    letI : (((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor.Monoidal :=
      PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) d) φ
    letI : ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor.Monoidal :=
      quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d) φ
    letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)
    letI := Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)
    letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor.LaxMonoidal :=
      (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom X.as.unop)).toMonoidal.toLaxMonoidal
    letI : ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor.LaxMonoidal :=
      (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom Y.as.unop)).toMonoidal.toLaxMonoidal
    letI : (((((Over.map f).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) d.left d.right d.hom)).map φ).toFunctor ⋙ ((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app Y).toFunctor)).LaxMonoidal := by infer_instance
    letI : ((((abelianQuotientStackOverMapRestriction J f d.left d.right d.hom).app X).toFunctor ⋙ ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom)).map φ).toFunctor)).LaxMonoidal := by infer_instance
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op X.as.unop⟩
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).monoidal ⟨op Y.as.unop⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (X.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op X.as.unop⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) d.left d.right d.hom (Over.mk (Y.as.unop.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op Y.as.unop⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) X.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op X.as.unop⟩
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.left) ((J.overMapPullback AddCommGrpCat.{w} f).obj d.right) ((J.overMapPullback AddCommGrpCat.{w} f).map d.hom) Y.as.unop) :=
      (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj d)).symmetric ⟨op Y.as.unop⟩
    have cast_inj : ∀ {α β : Type w} (h : α = β) {a b : α}, cast h a = cast h b → a = b := by
      intro α β h a b hh
      cases h
      exact hh
    refine Stacks.CategoryTheory.NatTrans.isMonoidal_of_tensor _ ?_
    intro a b
    apply quotientPicard_overmapTensorHomExt J f d Y.as.unop
    intro W p q
    have hB := quotientPicard_overmapNaturalityMonoidal_lhs J f d φ a b W p q
    have hC := quotientPicard_overmapNaturalityMonoidal_rhs J f d φ a b W p q
    have hcomb := hB.trans hC.symm
    have hcast := congrArg (overmapOfSection J f d.left d.right d.hom X.as.unop (a ⊗ b)
      ((Over.map φ.as.unop).obj W)) hcomb
    rw [overmapOfSection_overmapSection, overmapOfSection_overmapSection] at hcast
    exact cast_inj _ hcast


end HodgeAtoms.Stack
