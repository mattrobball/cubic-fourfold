module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)

/-- The naturality component of the quotient stack slice restriction is the
identity on underlying torsor sections. -/
theorem abelianQuotientStackSliceRestriction_naturality_app_apply (U : C)
    {X Y : LocallyDiscrete (Over U)ᵒᵖ} (f : X ⟶ Y)
    (x : (((Over.forget U).op.toPseudofunctor.comp
      (abelianQuotientStack J A B d)).obj X))
    (W : Over Y.as.unop)
    (p : ((((Over.forget U).op.toPseudofunctor.comp
        (abelianQuotientStack J A B d)).map f ≫
        (abelianQuotientStackSliceRestriction J A B d U).app Y).toFunctor.obj
      x).torsor.sheaf.obj.obj (op W)) :
    fwdSection J A B d U X.as.unop x ((Over.map f.as.unop).obj W)
        (cast (congrArg (fun G => (G.obj x).torsor.sheaf.obj.obj
          (op ((Over.map f.as.unop).obj W)))
          (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U X.as.unop))
          ((((abelianQuotientStackSliceRestriction J A B d U).naturality f).hom.toNatTrans.app
            x).toIso.hom.hom.hom.app (op W) p)) =
      fwdSection J A B d U Y.as.unop
        ((((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J A B d)).map f).toFunctor.obj x) W
        (cast (congrArg (fun G => (G.obj
          ((((Over.forget U).op.toPseudofunctor.comp
            (abelianQuotientStack J A B d)).map f).toFunctor.obj x)).torsor.sheaf.obj.obj
          (op W))
          (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U Y.as.unop))
          p) := by
  rfl

/-- B-quantified form of the tensorator generator formula of
`quotient_picard_slice_braided`: every braided structure on `fwdFunctor` at `V`
heterogeneously equal to the chosen one sends contracted-product sections of
forward-transported sections to the forward transport of the contracted
product. Stated for every such structure, so no transport of the chosen
structure along `abelianQuotientStackSliceRestriction_app_toFunctor` is needed
to apply `Classical.choose_spec`. -/
theorem abelianQuotientStackSliceRestriction_app_mu_apply_of_braided (U : C) (V : Over U)
    [∀ W : C, HasWeakSheafify (J.over W) (Type w)]
    [∀ W : C, (J.over W).WEqualsLocallyBijective (Type w)]
    [∀ W : Over U, HasWeakSheafify ((J.over U).over W) (Type w)]
    [∀ W : Over U, ((J.over U).over W).WEqualsLocallyBijective (Type w)] :
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J A B d)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d))).monoidal ⟨op V⟩
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J A B d)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d))).symmetric ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects J A B d V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J A B d V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J A B d V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V)).toBraidedCategory
    ∀ Bf : (fwdFunctor J A B d U V).Braided,
      HEq (Classical.choose (quotientPicard_sliceBraided J U (Arrow.mk d) V)) Bf →
      ∀ (a b : sliceQuotientObjects J A B d V.left) (W : Over V)
          (p : a.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
          (q : b.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
        (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ Bf.toMonoidal.toLaxMonoidal
          a b).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over U) (A.over U) (B.over U)
              ((J.overPullback AddCommGrpCat.{w} U).map d) V
              ((fwdFunctor J A B d U V).obj a)
              ((fwdFunctor J A B d U V).obj b) W
              (fwdOfSection J A B d U V a W p)
              (fwdOfSection J A B d U V b W q)) =
          fwdOfSection J A B d U V (a ⊗ b) W
            (quotientPicardSection J A B d V.left a b
              (V.iteratedSliceForward.obj W) p q) := by
  intro Bf hBf a b W p q
  exact Classical.choose_spec (quotientPicard_sliceBraided J U (Arrow.mk d) V) Bf hBf a b W p q

/-- The tensorator of the chosen braided structure on a slice restriction
component sends contracted-product sections to the corresponding
contracted-product sections over the iterated slice. -/
theorem abelianQuotientStackSliceRestriction_app_mu_apply (U : C) (V : Over U)
    [∀ W : C, HasWeakSheafify (J.over W) (Type w)]
    [∀ W : C, (J.over W).WEqualsLocallyBijective (Type w)]
    [∀ W : Over U, HasWeakSheafify ((J.over U).over W) (Type w)]
    [∀ W : Over U, ((J.over U).over W).WEqualsLocallyBijective (Type w)] :
    letI : MonoidalCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J A B d)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d))).monoidal ⟨op V⟩
    letI : SymmetricCategory
        (((Over.forget U).op.toPseudofunctor.comp
          (abelianQuotientStack J A B d)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d)).obj ⟨op V⟩) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d))).symmetric ⟨op V⟩
    letI : MonoidalCategory (sliceQuotientObjects J A B d V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d)).monoidal
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : MonoidalCategory
        (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d))).monoidal ⟨op V⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d V.left) :=
      (PicardStackDiagram.ofArrow J (Arrow.mk d)).symmetric
        ((Over.forget U).op.toPseudofunctor.obj ⟨op V⟩)
    letI : SymmetricCategory
        (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V) :=
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (Arrow.mk d))).symmetric ⟨op V⟩
    letI : BraidedCategory (sliceQuotientObjects J A B d V.left) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects J A B d V.left)).toBraidedCategory
    letI : BraidedCategory
        (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V)).toBraidedCategory
    letI := Classical.choose (quotientPicard_sliceBraided J U (Arrow.mk d) V)
    ∀ (a b : sliceQuotientObjects J A B d V.left) (W : Over V)
      (p' : (((abelianQuotientStackSliceRestriction J A B d U).app ⟨op V⟩).toFunctor.obj a).torsor.sheaf.obj.obj (op W))
      (q' : (((abelianQuotientStackSliceRestriction J A B d U).app ⟨op V⟩).toFunctor.obj b).torsor.sheaf.obj.obj (op W)),
      ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _
        (Classical.choose (quotientPicard_sliceBraided J U (Arrow.mk d) V)).toMonoidal.toLaxMonoidal a b).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over U) (A.over U) (B.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d) V
          (((abelianQuotientStackSliceRestriction J A B d U).app ⟨op V⟩).toFunctor.obj a)
          (((abelianQuotientStackSliceRestriction J A B d U).app ⟨op V⟩).toFunctor.obj b) W p' q'))
      = cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op W))
          (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V)).symm
          (fwdOfSection J A B d U V (a ⊗ b) W
            (quotientPicardSection J A B d V.left a b (V.iteratedSliceForward.obj W)
              (fwdSection J A B d U V a W
                (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op W))
                  (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V)) p'))
              (fwdSection J A B d U V b W
                (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op W))
                  (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V)) q')))) := by
  intro a b W p' q'
  have hspec := abelianQuotientStackSliceRestriction_app_mu_apply_of_braided J A B d U V
    (Classical.choose (quotientPicard_sliceBraided J U (Arrow.mk d) V)) (by exact HEq.rfl)
    a b W
    (fwdSection J A B d U V a W
      (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op W))
        (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V)) p'))
    (fwdSection J A B d U V b W
      (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op W))
        (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V)) q'))
  simp only [fwdOfSection_fwdSection] at hspec
  exact hspec

/-- A forward-transported section is heterogeneously equal to the source
section: `fwdOfSection` is the identity on sections, read across the two
section types over `W` and over the iterated slice. -/
theorem fwdOfSection_heq (U : C) (V : Over U)
    (x : sliceQuotientObjects J A B d V.left) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    HEq (fwdOfSection J A B d U V x W p) p := HEq.rfl

/-- The hom component of the naturality isomorphism of the quotient stack
slice restriction along `g : V' ⟶ V` over `U` is the identity on underlying
torsor sections, read through forward transport, for a section of the
forward transport of the restriction of `x`.  The casts are along
`abelianQuotientStackSliceRestriction_app_toFunctor`, kept literal from
`abelianQuotientStackSliceRestriction_naturality_app_apply`. -/
theorem abelianQuotientStackSliceRestriction_naturality_hom_apply (U : C)
    {V V' : Over U} (g : V' ⟶ V) (x : sliceQuotientObjects J A B d V.left)
    (W : Over V')
    (q : ((fwdFunctor J A B d U V').obj
      ((QuotientObject.pullbackFunctor J A B d g.left).obj x)).torsor.sheaf.obj.obj (op W)) :
    fwdSection J A B d U V x ((Over.map g).obj W)
        (cast (congrArg (fun G => (G.obj x).torsor.sheaf.obj.obj
            (op ((Over.map g).obj W)))
            (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V))
          ((((abelianQuotientStackSliceRestriction J A B d U).naturality
            (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete (Over U)ᵒᵖ) ⟶ ⟨op V'⟩)).hom.toNatTrans.app
              x).toIso.hom.hom.hom.app (op W)
            (cast (congrArg (fun G => (G.obj
                ((QuotientObject.pullbackFunctor J A B d g.left).obj x)).torsor.sheaf.obj.obj
              (op W))
                (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V').symm) q))) =
      fwdSection J A B d U V' ((QuotientObject.pullbackFunctor J A B d g.left).obj x) W q := by
  exact abelianQuotientStackSliceRestriction_naturality_app_apply J A B d U
    (⟨g.op⟩ : (⟨op V⟩ : LocallyDiscrete (Over U)ᵒᵖ) ⟶ ⟨op V'⟩) x W _

section OverMapApi

variable {U V : C} (f : V ⟶ U) (A' B' : Sheaf (J.over U) AddCommGrpCat.{w}) (d' : A' ⟶ B')
variable [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
variable [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
variable [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]

/-- B-quantified form of the tensorator generator formula of
`quotientPicard_overmapBraided`: every braided structure on `overmapFunctor`
at `T` heterogeneously equal to the chosen one sends contracted-product
sections of overmap-transported sections to the overmap transport of the
contracted product. -/
theorem abelianQuotientStackOverMapRestriction_app_mu_apply_of_braided (T : Over V) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A' B' d')).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk d')).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d')).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk d'))).monoidal ⟨op T⟩
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A' B' d')).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk d')).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d')).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk d'))).symmetric ⟨op T⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk d')).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d') T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk d'))).monoidal ⟨op T⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk d')).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d') T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk d'))).symmetric ⟨op T⟩
    letI : BraidedCategory (sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f))) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d') T) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d') T)).toBraidedCategory
    ∀ Bf : (overmapFunctor J f A' B' d' T).Braided,
      HEq (Classical.choose (quotientPicard_overmapBraided J f A' B' d' T)) Bf →
      ∀ (a b : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
          (W : Over (Over.mk T.hom))
          (p : a.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)))
          (q : b.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))),
        (@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ Bf.toMonoidal.toLaxMonoidal
          a b).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
              ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
              ((J.overMapPullback AddCommGrpCat.{w} f).map d') T
              ((overmapFunctor J f A' B' d' T).obj a)
              ((overmapFunctor J f A' B' d' T).obj b) W
              (overmapOfSection J f A' B' d' T a W p)
              (overmapOfSection J f A' B' d' T b W q)) =
          overmapOfSection J f A' B' d' T (a ⊗ b) W
            (quotientPicardSection (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) a b
              ((overMapSliceForward f T).obj W) p q) := by
  intro Bf hBf a b W p q
  exact Classical.choose_spec (quotientPicard_overmapBraided J f A' B' d' T) Bf hBf a b W p q

/-- The tensorator of the chosen braided structure on an overmap restriction
component sends contracted-product sections to the corresponding
contracted-product sections over the double slice. -/
theorem abelianQuotientStackOverMapRestriction_app_mu_apply (T : Over V) :
    letI : MonoidalCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A' B' d')).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk d')).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d')).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk d'))).monoidal ⟨op T⟩
    letI : SymmetricCategory
        (((Over.map f).op.toPseudofunctor.comp
          (abelianQuotientStack (J.over U) A' B' d')).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk d')).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory
        ((abelianQuotientStack (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d')).obj ⟨op T⟩) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk d'))).symmetric ⟨op T⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk d')).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d') T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk d'))).monoidal ⟨op T⟩
    letI : SymmetricCategory (sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f))) :=
      (PicardStackDiagram.ofArrow (J.over U) (Arrow.mk d')).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d') T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (Arrow.mk d'))).symmetric ⟨op T⟩
    letI : BraidedCategory (sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f))) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))).toBraidedCategory
    letI : BraidedCategory (sliceQuotientObjects (J.over V)
        ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
        ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
        ((J.overMapPullback AddCommGrpCat.{w} f).map d') T) :=
      (inferInstance : SymmetricCategory
        (sliceQuotientObjects (J.over V)
          ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d') T)).toBraidedCategory
    letI := Classical.choose (quotientPicard_overmapBraided J f A' B' d' T)
    ∀ (a b : sliceQuotientObjects (J.over U) A' B' d' (Over.mk (T.hom ≫ f)))
      (W : Over (Over.mk T.hom))
      (p' : (((abelianQuotientStackOverMapRestriction J f A' B' d').app
        ⟨op T⟩).toFunctor.obj a).torsor.sheaf.obj.obj (op W))
      (q' : (((abelianQuotientStackOverMapRestriction J f A' B' d').app
        ⟨op T⟩).toFunctor.obj b).torsor.sheaf.obj.obj (op W)),
      ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _
        (Classical.choose (quotientPicard_overmapBraided J f A' B' d' T)).toMonoidal.toLaxMonoidal
        a b).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).obj A')
          ((J.overMapPullback AddCommGrpCat.{w} f).obj B')
          ((J.overMapPullback AddCommGrpCat.{w} f).map d') T
          (((abelianQuotientStackOverMapRestriction J f A' B' d').app ⟨op T⟩).toFunctor.obj a)
          (((abelianQuotientStackOverMapRestriction J f A' B' d').app ⟨op T⟩).toFunctor.obj b)
          W p' q'))
      = cast (congrArg (fun H => (H.obj (a ⊗ b)).torsor.sheaf.obj.obj (op W))
          (abelianQuotientStackOverMapRestriction_app_toFunctor J f A' B' d' T)).symm
          (overmapOfSection J f A' B' d' T (a ⊗ b) W
            (quotientPicardSection (J.over U) A' B' d' (Over.mk (T.hom ≫ f)) a b
              ((overMapSliceForward f T).obj W)
              (overmapSection J f A' B' d' T a W
                (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op W))
                  (abelianQuotientStackOverMapRestriction_app_toFunctor J f A' B' d' T)) p'))
              (overmapSection J f A' B' d' T b W
                (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op W))
                  (abelianQuotientStackOverMapRestriction_app_toFunctor J f A' B' d' T)) q')))) := by
  intro a b W p' q'
  have hspec := abelianQuotientStackOverMapRestriction_app_mu_apply_of_braided J f A' B' d' T
    (Classical.choose (quotientPicard_overmapBraided J f A' B' d' T)) (by exact HEq.rfl)
    a b W
    (overmapSection J f A' B' d' T a W
      (cast (congrArg (fun H => (H.obj a).torsor.sheaf.obj.obj (op W))
        (abelianQuotientStackOverMapRestriction_app_toFunctor J f A' B' d' T)) p'))
    (overmapSection J f A' B' d' T b W
      (cast (congrArg (fun H => (H.obj b).torsor.sheaf.obj.obj (op W))
        (abelianQuotientStackOverMapRestriction_app_toFunctor J f A' B' d' T)) q'))
  simp only [overmapOfSection_overmapSection] at hspec
  exact hspec

/-- The hom component of the naturality isomorphism of the quotient stack
overmap restriction along `ψ : T' ⟶ T` over `V` is, at every section, the
restriction map along the equality of double-slice objects of
`overmapNatIsoObj`, read through overmap transport. -/
theorem abelianQuotientStackOverMapRestriction_naturality_hom_apply
    {T' T : Over V} (ψ : T' ⟶ T)
    (x : (((Over.map f).op.toPseudofunctor.comp
      (abelianQuotientStack (J.over U) A' B' d')).obj ⟨op T⟩))
    (W : Over (Over.mk T'.hom))
    (q : ((((Over.map f).op.toPseudofunctor.comp
        (abelianQuotientStack (J.over U) A' B' d')).map
        (⟨ψ.op⟩ : (⟨op T⟩ : LocallyDiscrete (Over V)ᵒᵖ) ⟶ ⟨op T'⟩) ≫
        (abelianQuotientStackOverMapRestriction J f A' B' d').app ⟨op T'⟩).toFunctor.obj
      x).torsor.sheaf.obj.obj (op W)) :
    overmapSection J f A' B' d' T x ((Over.map ψ).obj W)
        (cast (congrArg (fun G => (G.obj x).torsor.sheaf.obj.obj
          (op ((Over.map ψ).obj W)))
          (abelianQuotientStackOverMapRestriction_app_toFunctor J f A' B' d' T))
          ((((abelianQuotientStackOverMapRestriction J f A' B' d').naturality
            (⟨ψ.op⟩ : (⟨op T⟩ : LocallyDiscrete (Over V)ᵒᵖ) ⟶ ⟨op T'⟩)).hom.toNatTrans.app
              x).toIso.hom.hom.hom.app (op W) q)) =
      cast (congrArg (fun Z => x.torsor.sheaf.obj.obj (op Z)) (overmapNatIsoObj f ψ W))
        (overmapSection J f A' B' d' T'
          ((((Over.map f).op.toPseudofunctor.comp
            (abelianQuotientStack (J.over U) A' B' d')).map
            (⟨ψ.op⟩ : (⟨op T⟩ : LocallyDiscrete (Over V)ᵒᵖ) ⟶ ⟨op T'⟩)).toFunctor.obj x) W
          (cast (congrArg (fun G => (G.obj
            ((((Over.map f).op.toPseudofunctor.comp
              (abelianQuotientStack (J.over U) A' B' d')).map
              (⟨ψ.op⟩ : (⟨op T⟩ : LocallyDiscrete (Over V)ᵒᵖ) ⟶ ⟨op T'⟩)).toFunctor.obj
              x)).torsor.sheaf.obj.obj (op W))
            (abelianQuotientStackOverMapRestriction_app_toFunctor J f A' B' d' T')) q)) := by
  rfl


end OverMapApi

end HodgeAtoms.Stack
