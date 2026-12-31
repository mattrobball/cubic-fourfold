module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_generator
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

noncomputable section

variable {C : Type u} [Category.{v} C]

/-- Pullback of an arrow of sheaves on `(C, J)` to the slice `C/U`. -/
public abbrev compPullU (J : GrothendieckTopology C) (U : C)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}) :=
  (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d

/-- Pullback of an arrow of sheaves on `(C, J)` to the slice `C/V`. -/
public abbrev compPullV (J : GrothendieckTopology C) (V : C)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}) :=
  (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d

/-- Iterated pullback of an arrow of sheaves on `(C, J)`: first to `C/U`, then along `f : V ⟶ U`. -/
public abbrev compPullVU (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}) :=
  (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj (compPullU J U d)

/-- The canonical identification `S(G(d)) ⟶ D(d)` of arrows on `C/V` from `overPullback_eq_comp`. -/
public abbrev compCanonIso (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) :
    compPullVU J f d ⟶ compPullV J V d :=
  (eqToIso (congrArg Functor.mapArrow
    (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d

/-- Base fibre quotient objects at `T.left` for `d`. -/
public abbrev compSrcQuot (J : GrothendieckTopology C) {V : C}
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :=
  sliceQuotientObjects J d.left d.right d.hom T.left

/-- Intermediate fibre quotient objects on `C/U` at `Over.mk (T.hom ≫ f)`. -/
public abbrev compMidUQuot (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :=
  sliceQuotientObjects (J.over U)
    ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
    ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
    ((J.overPullback AddCommGrpCat.{w} U).map d.hom) (Over.mk (T.hom ≫ f))

/-- Intermediate fibre quotient objects on `C/V` at `T` for the iterated pullback `S(G(d))`. -/
public abbrev compMidVQuot (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :=
  sliceQuotientObjects (J.over V)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj ((J.overPullback AddCommGrpCat.{w} U).obj d.left))
    ((J.overMapPullback AddCommGrpCat.{w} f).obj ((J.overPullback AddCommGrpCat.{w} U).obj d.right))
    ((J.overMapPullback AddCommGrpCat.{w} f).map ((J.overPullback AddCommGrpCat.{w} U).map d.hom)) T

/-- Target fibre quotient objects on `C/V` at `T` for the direct pullback `D(d)`. -/
public abbrev compTgtQuot (J : GrothendieckTopology C) {V : C}
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :=
  sliceQuotientObjects (J.over V)
    ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
    ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
    ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T

instance {J : GrothendieckTopology C} {V : C}
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    Category (compSrcQuot J d T) := by
  unfold compSrcQuot
  infer_instance

instance {J : GrothendieckTopology C} {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    Category (compMidUQuot J f d T) := by
  unfold compMidUQuot
  infer_instance

instance {J : GrothendieckTopology C} {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    Category (compMidVQuot J f d T) := by
  unfold compMidVQuot
  infer_instance

instance {J : GrothendieckTopology C} {V : C}
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    Category (compTgtQuot J d T) := by
  unfold compTgtQuot
  infer_instance

/-- First successive factor: forward slice transport from `C` to `C/U` at `Over.mk (T.hom ≫ f)`. -/
public abbrev compFwdU (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    compSrcQuot J d T ⥤ compMidUQuot J f d T :=
  fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))

/-- Second successive factor: over-map transport along `f` at `T`. -/
public abbrev compOvermap (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    compMidUQuot J f d T ⥤ compMidVQuot J f d T :=
  overmapFunctor J f
    ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
    ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
    ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T

/-- Third successive factor: slice push-forward along `compCanonIso J f d` at `T`. -/
public abbrev compPushC (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V)
    [HasWeakSheafify ((J.over V).over T) (Type w)]
    [((J.over V).over T).WEqualsLocallyBijective (Type w)] :
    compMidVQuot J f d T ⥤ compTgtQuot J d T :=
  QuotientObject.slicePushforward
    (compCanonIso J f d).left (compCanonIso J f d).right (compCanonIso J f d).w.symm T

/-- Direct factor: forward slice transport from `C` to `C/V` at `T`. -/
public abbrev compFwdV (J : GrothendieckTopology C) {V : C}
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    compSrcQuot J d T ⥤ compTgtQuot J d T :=
  fwdFunctor J d.left d.right d.hom V T

/-- First two successive factors composed: `compFwdU ⋙ compOvermap`. -/
public abbrev compSuccTwo (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    compSrcQuot J d T ⥤ compMidVQuot J f d T :=
  compFwdU J f d T ⋙ compOvermap J f d T

/-- All three successive factors composed: `compFwdU ⋙ compOvermap ⋙ compPushC`. -/
public abbrev compSuccThree (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V)
    [HasWeakSheafify ((J.over V).over T) (Type w)]
    [((J.over V).over T).WEqualsLocallyBijective (Type w)] :
    compSrcQuot J d T ⥤ compTgtQuot J d T :=
  compFwdU J f d T ⋙ compOvermap J f d T ⋙ compPushC J f d T

/-- Group-sheaf morphism over `T` induced by `(compCanonIso J f d).left`. -/
public abbrev compToMapC (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :=
  (abelianSheafToGrpSheaf ((J.over V).over T)).map
    (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).left)

end

/-- Extensionality for maps out of a tensor product in the direct fibre: two maps agree
once they agree on contracted products of pushed sections of the two-step transport torsors. -/
private theorem quotientPicard_overmapComposite_local_ext
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    letI : MonoidalCategory (compTgtQuot J d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).monoidal ⟨op T⟩
    ∀ (a b : compSrcQuot J d T) {z : compTgtQuot J d T}
    {φ ψ : (compSuccThree J f d T).obj a ⊗ (compSuccThree J f d T).obj b ⟶ z},
    (∀ (W : Over T)
      (s : ((compSuccTwo J f d T).obj a).torsor.sheaf.obj.obj (op W))
      (t : ((compSuccTwo J f d T).obj b).torsor.sheaf.obj.obj (op W)),
      φ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over V)
            ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
            ((compSuccThree J f d T).obj a) ((compSuccThree J f d T).obj b) W
            ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op W) s)
            ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op W) t)) =
        ψ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over V)
            ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
            ((compSuccThree J f d T).obj a) ((compSuccThree J f d T).obj b) W
            ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op W) s)
            ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op W) t))) →
    φ = ψ := by
  let _ : MonoidalCategory (compTgtQuot J d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).monoidal ⟨op T⟩
  intro a b z φ ψ test
  apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
  ext X x
  apply (z.torsor.sheaf.property.isSheafFor _
    (((J.over V).over T).intersection_covering
      (((compSuccTwo J f d T).obj a).torsor.coversTop X.unop)
      (((compSuccTwo J f d T).obj b).torsor.coversTop X.unop))).isSeparatedFor.ext
  rintro Z k ⟨⟨⟨X1, ⟨s⟩⟩, ⟨i⟩⟩, ⟨⟨Y2, ⟨t⟩⟩, ⟨j⟩⟩⟩
  change z.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X x) =
    z.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X x)
  rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
  have hq := test Z
    (((compSuccTwo J f d T).obj a).torsor.sheaf.obj.map i.op s)
    (((compSuccTwo J f d T).obj b).torsor.sheaf.obj.map j.op t)
  obtain ⟨a0, ha⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
      (((J.overPullback AddCommGrpCat.{w} V).obj d.left).over T)).obj.obj (op Z))
    (quotientPicardSection (J.over V)
      ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
      ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
      ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
      ((compSuccThree J f d T).obj a) ((compSuccThree J f d T).obj b) Z
      ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op Z)
        (((compSuccTwo J f d T).obj a).torsor.sheaf.obj.map i.op s))
      ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op Z)
        (((compSuccTwo J f d T).obj b).torsor.sheaf.obj.map j.op t)))
    (((compSuccThree J f d T).obj a ⊗ (compSuccThree J f d T).obj b).torsor.sheaf.obj.map k.op x)
  change φ.toIso.hom.hom.hom.app (op Z) _ = ψ.toIso.hom.hom.hom.app (op Z) _
  rw [← ha, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul, hq]

/-- Reduction of the tensorator of `compSuccThree` on pushed sections of `compFwdU ⋙ compOvermap`. -/
private theorem quotientPicard_overmapComposite_lhs
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    letI : MonoidalCategory (compSrcQuot J d T) :=
      (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (compMidUQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (compMidVQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).monoidal ⟨op T⟩
    letI : MonoidalCategory (compTgtQuot J d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).monoidal ⟨op T⟩
    letI : SymmetricCategory (compSrcQuot J d T) :=
      (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (compMidUQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (compMidVQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).symmetric ⟨op T⟩
    letI : SymmetricCategory (compTgtQuot J d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).symmetric ⟨op T⟩
    letI : BraidedCategory (compSrcQuot J d T) :=
      (inferInstance : SymmetricCategory (compSrcQuot J d T)).toBraidedCategory
    letI : BraidedCategory (compMidUQuot J f d T) :=
      (inferInstance : SymmetricCategory (compMidUQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (compMidVQuot J f d T) :=
      (inferInstance : SymmetricCategory (compMidVQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (compTgtQuot J d T) :=
      (inferInstance : SymmetricCategory (compTgtQuot J d T)).toBraidedCategory
    ∀ (B1 : (compFwdU J f d T).Braided),
      HEq (quotientPicard_sliceBraidedSel J U d (Over.mk (T.hom ≫ f))) B1 →
    ∀ (B2 : (compOvermap J f d T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T) B2 →
    ∀ (B3 : (compPushC J f d T).Braided),
      HEq B3 (Classical.choose (QuotientObject.pushforward_local_additive (J := J.over V)
        (d := (compPullVU J f d).hom) (d' := (compPullV J V d).hom) T
        (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).left) 0
        (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).right) 0
        ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
          (CommSq.mk (compCanonIso J f d).w.symm)).w)
        ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    letI : (compFwdU J f d T).LaxMonoidal := B1.toMonoidal.toLaxMonoidal
    letI : (compOvermap J f d T).LaxMonoidal := B2.toMonoidal.toLaxMonoidal
    letI : (compPushC J f d T).LaxMonoidal := B3.toMonoidal.toLaxMonoidal
    ∀ (a b : compSrcQuot J d T) (W : Over T)
      (p : a.torsor.sheaf.obj.obj (op (T.iteratedSliceForward.obj W)))
      (q : b.torsor.sheaf.obj.obj (op (T.iteratedSliceForward.obj W))),
      (Functor.LaxMonoidal.μ (compSuccThree J f d T) a b).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
          ((compSuccThree J f d T).obj a) ((compSuccThree J f d T).obj b) W
          ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op W)
            (overmapOfSection J f
              ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
              ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
              ((compFwdU J f d T).obj a) W
              (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a
                ((overMapSliceForward f T).obj W) p)))
          ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op W)
            (overmapOfSection J f
              ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
              ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
              ((compFwdU J f d T).obj b) W
              (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b
                ((overMapSliceForward f T).obj W) q)))) =
      (((compSuccTwo J f d T).obj (a ⊗ b)).torsor.toMap (compToMapC J f d T)).hom.app (op W)
        (overmapOfSection J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
          ((compFwdU J f d T).obj (a ⊗ b)) W
          (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) (a ⊗ b : compSrcQuot J d T)
            ((overMapSliceForward f T).obj W)
            (quotientPicardSection J d.left d.right d.hom T.left a b
              (T.iteratedSliceForward.obj W) p q))) := by
  intro B1 hB1 B2 hB2 B3 hB3
  let _ : MonoidalCategory (compSrcQuot J d T) :=
    (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : MonoidalCategory (compMidUQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : MonoidalCategory (compMidVQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).monoidal ⟨op T⟩
  let _ : MonoidalCategory (compTgtQuot J d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).monoidal ⟨op T⟩
  let _ : SymmetricCategory (compSrcQuot J d T) :=
    (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : SymmetricCategory (compMidUQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : SymmetricCategory (compMidVQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).symmetric ⟨op T⟩
  let _ : SymmetricCategory (compTgtQuot J d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).symmetric ⟨op T⟩
  let _ : BraidedCategory (compSrcQuot J d T) :=
    (inferInstance : SymmetricCategory (compSrcQuot J d T)).toBraidedCategory
  let _ : BraidedCategory (compMidUQuot J f d T) :=
    (inferInstance : SymmetricCategory (compMidUQuot J f d T)).toBraidedCategory
  let _ : BraidedCategory (compMidVQuot J f d T) :=
    (inferInstance : SymmetricCategory (compMidVQuot J f d T)).toBraidedCategory
  let _ : BraidedCategory (compTgtQuot J d T) :=
    (inferInstance : SymmetricCategory (compTgtQuot J d T)).toBraidedCategory
  let _ : (compFwdU J f d T).LaxMonoidal := B1.toMonoidal.toLaxMonoidal
  let _ : (compOvermap J f d T).LaxMonoidal := B2.toMonoidal.toLaxMonoidal
  let _ : (compPushC J f d T).LaxMonoidal := B3.toMonoidal.toLaxMonoidal
  have app_comp : ∀ {x' y' z' : compTgtQuot J d T} (φ : x' ⟶ y') (ψ : y' ⟶ z') (W : Over T)
      (r : x'.torsor.sheaf.obj.obj (op W)),
      (φ ≫ ψ).toIso.hom.hom.hom.app (op W) r =
        ψ.toIso.hom.hom.hom.app (op W) (φ.toIso.hom.hom.hom.app (op W) r) :=
    fun _ _ _ _ => rfl
  intro a b W p q
  let sU := fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a
    ((overMapSliceForward f T).obj W) p
  let tU := fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b
    ((overMapSliceForward f T).obj W) q
  let sV := overmapOfSection J f
    ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
    ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
    ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
    ((compFwdU J f d T).obj a) W sU
  let tV := overmapOfSection J f
    ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
    ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
    ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
    ((compFwdU J f d T).obj b) W tU
  have hμ1 : Functor.LaxMonoidal.μ (compSuccThree J f d T) a b =
      Functor.LaxMonoidal.μ (compOvermap J f d T ⋙ compPushC J f d T)
        ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b) ≫
      (compOvermap J f d T ⋙ compPushC J f d T).map
        (Functor.LaxMonoidal.μ (compFwdU J f d T) a b) :=
    Functor.LaxMonoidal.comp_μ (compFwdU J f d T)
      (compOvermap J f d T ⋙ compPushC J f d T) a b
  have hμ2 : Functor.LaxMonoidal.μ (compOvermap J f d T ⋙ compPushC J f d T)
        ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b) =
      Functor.LaxMonoidal.μ (compPushC J f d T)
        ((compSuccTwo J f d T).obj a) ((compSuccTwo J f d T).obj b) ≫
      (compPushC J f d T).map
        (Functor.LaxMonoidal.μ (compOvermap J f d T)
          ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b)) :=
    Functor.LaxMonoidal.comp_μ (compOvermap J f d T) (compPushC J f d T)
      ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b)
  have hgen :
      (Functor.LaxMonoidal.μ (compPushC J f d T)
          ((compSuccTwo J f d T).obj a) ((compSuccTwo J f d T).obj b)).toIso.hom.hom.hom.app
        (op W)
        (quotientPicardSection (J.over V)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
          ((compSuccThree J f d T).obj a) ((compSuccThree J f d T).obj b) W
          ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op W) sV)
          ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op W) tV)) =
      (((compSuccTwo J f d T).obj a ⊗ (compSuccTwo J f d T).obj b).torsor.toMap
          (compToMapC J f d T)).hom.app (op W)
        (quotientPicardSection (J.over V)
          ((compPullVU J f d).left) ((compPullVU J f d).right) ((compPullVU J f d).hom) T
          ((compSuccTwo J f d T).obj a) ((compSuccTwo J f d T).obj b) W sV tV) := by
    obtain rfl := eq_of_heq hB3
    exact QuotientObject.pushforward_generator (J := J.over V)
      (d := (compPullVU J f d).hom) (d' := (compPullV J V d).hom) T
      (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).left)
      (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).right)
      ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
        (CommSq.mk (compCanonIso J f d).w.symm)).w)
      ((compSuccTwo J f d T).obj a) ((compSuccTwo J f d T).obj b) W sV tV
  have hcar2 : ∀ r,
      ((compPushC J f d T).map (Functor.LaxMonoidal.μ (compOvermap J f d T)
          ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b))).toIso.hom.hom.hom.app (op W)
        ((((compSuccTwo J f d T).obj a ⊗ (compSuccTwo J f d T).obj b).torsor.toMap
          (compToMapC J f d T)).hom.app (op W) r) =
      (((compOvermap J f d T).obj ((compFwdU J f d T).obj a ⊗ (compFwdU J f d T).obj b)).torsor.toMap
          (compToMapC J f d T)).hom.app (op W)
        ((Functor.LaxMonoidal.μ (compOvermap J f d T)
          ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b)).toIso.hom.hom.hom.app (op W) r) :=
    fun r => congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientIso.pushforwardCarrierMap_toMap
        (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).left)
        (Functor.LaxMonoidal.μ (compOvermap J f d T)
          ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b)))) r
  have hcar3 : ∀ r,
      ((compOvermap J f d T ⋙ compPushC J f d T).map
          (Functor.LaxMonoidal.μ (compFwdU J f d T) a b)).toIso.hom.hom.hom.app (op W)
        ((((compOvermap J f d T).obj
          ((compFwdU J f d T).obj a ⊗ (compFwdU J f d T).obj b)).torsor.toMap
            (compToMapC J f d T)).hom.app (op W) r) =
      (((compSuccTwo J f d T).obj (a ⊗ b)).torsor.toMap (compToMapC J f d T)).hom.app (op W)
        (((compOvermap J f d T).map
          (Functor.LaxMonoidal.μ (compFwdU J f d T) a b)).toIso.hom.hom.hom.app (op W) r) :=
    fun r => congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientIso.pushforwardCarrierMap_toMap
        (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).left)
        ((compOvermap J f d T).map (Functor.LaxMonoidal.μ (compFwdU J f d T) a b)))) r
  have hmu2 :
      (Functor.LaxMonoidal.μ (compOvermap J f d T)
          ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b)).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V)
          ((compPullVU J f d).left) ((compPullVU J f d).right) ((compPullVU J f d).hom) T
          ((compSuccTwo J f d T).obj a) ((compSuccTwo J f d T).obj b) W sV tV) =
      overmapOfSection J f
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
        ((compFwdU J f d T).obj a ⊗ (compFwdU J f d T).obj b) W
        (quotientPicardSection (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) (Over.mk (T.hom ≫ f))
          ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b)
          ((overMapSliceForward f T).obj W) sU tU) :=
    quotientPicard_overmapBraidedSel_spec J f
      ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
      ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
      ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T B2 hB2
      ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b) W sU tU
  have hmu1 :
      (Functor.LaxMonoidal.μ (compFwdU J f d T) a b).toIso.hom.hom.hom.app
        (op ((overMapSliceForward f T).obj W))
        (quotientPicardSection (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) (Over.mk (T.hom ≫ f))
          ((compFwdU J f d T).obj a) ((compFwdU J f d T).obj b)
          ((overMapSliceForward f T).obj W) sU tU) =
      fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) (a ⊗ b : compSrcQuot J d T)
        ((overMapSliceForward f T).obj W)
        (quotientPicardSection J d.left d.right d.hom T.left a b
          (T.iteratedSliceForward.obj W) p q) :=
    quotientPicard_sliceBraidedSel_spec J U d (Over.mk (T.hom ≫ f)) B1 hB1 a b
      ((overMapSliceForward f T).obj W) p q
  rw [hμ1, app_comp, hμ2, app_comp, hgen, hcar2, hcar3, hmu2]
  exact congrArg
    ((((compSuccTwo J f d T).obj (a ⊗ b)).torsor.toMap (compToMapC J f d T)).hom.app (op W))
    ((overmapFunctor_map_app J f _ _ _ T _ W _).trans
      (congrArg (overmapOfSection J f _ _ _ T ((compFwdU J f d T).obj (a ⊗ b)) W) hmu1))

/-- Pointwise monoidality of the fibre comparison for successive versus direct
restriction, on contracted products of pushed two-step sections. -/
private theorem quotientPicard_overmapComposite_pointwise
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    letI : MonoidalCategory (compSrcQuot J d T) :=
      (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (compMidUQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (compMidVQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).monoidal ⟨op T⟩
    letI : MonoidalCategory (compTgtQuot J d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).monoidal ⟨op T⟩
    letI : SymmetricCategory (compSrcQuot J d T) :=
      (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (compMidUQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (compMidVQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).symmetric ⟨op T⟩
    letI : SymmetricCategory (compTgtQuot J d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).symmetric ⟨op T⟩
    letI : BraidedCategory (compSrcQuot J d T) :=
      (inferInstance : SymmetricCategory (compSrcQuot J d T)).toBraidedCategory
    letI : BraidedCategory (compMidUQuot J f d T) :=
      (inferInstance : SymmetricCategory (compMidUQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (compMidVQuot J f d T) :=
      (inferInstance : SymmetricCategory (compMidVQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (compTgtQuot J d T) :=
      (inferInstance : SymmetricCategory (compTgtQuot J d T)).toBraidedCategory
    ∀ (θ : compSuccThree J f d T ≅ compFwdV J d T),
      (∀ (x : compSrcQuot J d T) (W : Over T)
        (q : ((compSuccTwo J f d T).obj x).torsor.sheaf.obj.obj (op W)),
        (θ.hom.app x).toIso.hom.hom.hom.app (op W)
            ((((compSuccTwo J f d T).obj x).torsor.toMap (compToMapC J f d T)).hom.app (op W) q) =
          fwdOfSection J d.left d.right d.hom V T x W
            (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
              ((overMapSliceForward f T).obj W)
              (overmapSection J f
                ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
                ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
                ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
                ((compFwdU J f d T).obj x) W q))) →
    ∀ (B1 : (compFwdU J f d T).Braided),
      HEq (quotientPicard_sliceBraidedSel J U d (Over.mk (T.hom ≫ f))) B1 →
    ∀ (B2 : (compOvermap J f d T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T) B2 →
    ∀ (B3 : (compPushC J f d T).Braided),
      HEq B3 (Classical.choose (QuotientObject.pushforward_local_additive (J := J.over V)
        (d := (compPullVU J f d).hom) (d' := (compPullV J V d).hom) T
        (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).left) 0
        (((J.over V).overPullback AddCommGrpCat.{w} T).map (compCanonIso J f d).right) 0
        ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
          (CommSq.mk (compCanonIso J f d).w.symm)).w)
        ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    ∀ (B4 : (compFwdV J d T).Braided),
      HEq (quotientPicard_sliceBraidedSel J V d T) B4 →
    letI : (compFwdU J f d T).LaxMonoidal := B1.toMonoidal.toLaxMonoidal
    letI : (compOvermap J f d T).LaxMonoidal := B2.toMonoidal.toLaxMonoidal
    letI : (compPushC J f d T).LaxMonoidal := B3.toMonoidal.toLaxMonoidal
    letI : (compFwdV J d T).LaxMonoidal := B4.toMonoidal.toLaxMonoidal
    ∀ (a b : compSrcQuot J d T) (W : Over T)
      (s : ((compSuccTwo J f d T).obj a).torsor.sheaf.obj.obj (op W))
      (t : ((compSuccTwo J f d T).obj b).torsor.sheaf.obj.obj (op W)),
      (Functor.LaxMonoidal.μ (compSuccThree J f d T) a b ≫
          θ.hom.app (a ⊗ b)).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
          ((compSuccThree J f d T).obj a) ((compSuccThree J f d T).obj b) W
          ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op W) s)
          ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op W) t)) =
      ((θ.hom.app a ⊗ₘ θ.hom.app b) ≫
          Functor.LaxMonoidal.μ (compFwdV J d T) a b).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
          ((compSuccThree J f d T).obj a) ((compSuccThree J f d T).obj b) W
          ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op W) s)
          ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op W) t)) := by
  intro θ hθ B1 hB1 B2 hB2 B3 hB3 B4 hB4
  let _ : MonoidalCategory (compSrcQuot J d T) :=
    (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : MonoidalCategory (compMidUQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : MonoidalCategory (compMidVQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).monoidal ⟨op T⟩
  let _ : MonoidalCategory (compTgtQuot J d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).monoidal ⟨op T⟩
  let _ : SymmetricCategory (compSrcQuot J d T) :=
    (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : SymmetricCategory (compMidUQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : SymmetricCategory (compMidVQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).symmetric ⟨op T⟩
  let _ : SymmetricCategory (compTgtQuot J d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).symmetric ⟨op T⟩
  let _ : BraidedCategory (compSrcQuot J d T) :=
    (inferInstance : SymmetricCategory (compSrcQuot J d T)).toBraidedCategory
  let _ : BraidedCategory (compMidUQuot J f d T) :=
    (inferInstance : SymmetricCategory (compMidUQuot J f d T)).toBraidedCategory
  let _ : BraidedCategory (compMidVQuot J f d T) :=
    (inferInstance : SymmetricCategory (compMidVQuot J f d T)).toBraidedCategory
  let _ : BraidedCategory (compTgtQuot J d T) :=
    (inferInstance : SymmetricCategory (compTgtQuot J d T)).toBraidedCategory
  let _ : (compFwdU J f d T).LaxMonoidal := B1.toMonoidal.toLaxMonoidal
  let _ : (compOvermap J f d T).LaxMonoidal := B2.toMonoidal.toLaxMonoidal
  let _ : (compPushC J f d T).LaxMonoidal := B3.toMonoidal.toLaxMonoidal
  let _ : (compFwdV J d T).LaxMonoidal := B4.toMonoidal.toLaxMonoidal
  have app_comp : ∀ {x' y' z' : compTgtQuot J d T} (φ : x' ⟶ y') (ψ : y' ⟶ z') (W : Over T)
      (r : x'.torsor.sheaf.obj.obj (op W)),
      (φ ≫ ψ).toIso.hom.hom.hom.app (op W) r =
        ψ.toIso.hom.hom.hom.app (op W) (φ.toIso.hom.hom.hom.app (op W) r) :=
    fun _ _ _ _ => rfl
  intro a b W s t
  obtain ⟨s', rfl⟩ : ∃ s',
      overmapOfSection J f
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
        ((compFwdU J f d T).obj a) W s' = s :=
    ⟨_, overmapOfSection_overmapSection J f _ _ _ T _ W s⟩
  obtain ⟨p, rfl⟩ : ∃ p,
      fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a
        ((overMapSliceForward f T).obj W) p = s' :=
    ⟨_, fwdOfSection_fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a _ s'⟩
  obtain ⟨t', rfl⟩ : ∃ t',
      overmapOfSection J f
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
        ((compFwdU J f d T).obj b) W t' = t :=
    ⟨_, overmapOfSection_overmapSection J f _ _ _ T _ W t⟩
  obtain ⟨q, rfl⟩ : ∃ q,
      fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b
        ((overMapSliceForward f T).obj W) q = t' :=
    ⟨_, fwdOfSection_fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b _ t'⟩
  have hlhs := quotientPicard_overmapComposite_lhs J f d T B1 hB1 B2 hB2 B3 hB3 a b W p q
  have hred_ab :
      fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) (a ⊗ b : compSrcQuot J d T)
        ((overMapSliceForward f T).obj W)
        (overmapSection J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
          ((compFwdU J f d T).obj (a ⊗ b)) W
          (overmapOfSection J f
            ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
            ((compFwdU J f d T).obj (a ⊗ b)) W
            (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) (a ⊗ b : compSrcQuot J d T)
              ((overMapSliceForward f T).obj W)
              (quotientPicardSection J d.left d.right d.hom T.left a b
                (T.iteratedSliceForward.obj W) p q)))) =
      quotientPicardSection J d.left d.right d.hom T.left a b
        (T.iteratedSliceForward.obj W) p q := by
    rw [overmapSection_overmapOfSection]
    exact fwdSection_fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f))
      (a ⊗ b : compSrcQuot J d T) ((overMapSliceForward f T).obj W) _
  have hred_a :
      fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a
        ((overMapSliceForward f T).obj W)
        (overmapSection J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
          ((compFwdU J f d T).obj a) W
          (overmapOfSection J f
            ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
            ((compFwdU J f d T).obj a) W
            (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a
              ((overMapSliceForward f T).obj W) p))) = p := by
    rw [overmapSection_overmapOfSection]
    exact fwdSection_fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a
      ((overMapSliceForward f T).obj W) p
  have hred_b :
      fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b
        ((overMapSliceForward f T).obj W)
        (overmapSection J f
          ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
          ((compFwdU J f d T).obj b) W
          (overmapOfSection J f
            ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
            ((compFwdU J f d T).obj b) W
            (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b
              ((overMapSliceForward f T).obj W) q))) = q := by
    rw [overmapSection_overmapOfSection]
    exact fwdSection_fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b
      ((overMapSliceForward f T).obj W) q
  have hmu4 :
      (Functor.LaxMonoidal.μ (compFwdV J d T) a b).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
          ((compFwdV J d T).obj a) ((compFwdV J d T).obj b) W
          (fwdOfSection J d.left d.right d.hom V T a W p)
          (fwdOfSection J d.left d.right d.hom V T b W q)) =
      fwdOfSection J d.left d.right d.hom V T (a ⊗ b) W
        (quotientPicardSection J d.left d.right d.hom T.left a b
          (T.iteratedSliceForward.obj W) p q) :=
    quotientPicard_sliceBraidedSel_spec J V d T B4 hB4 a b W p q
  have h3 :
      ((θ.hom.app a ⊗ₘ θ.hom.app b).toIso.hom.hom.hom.app (op W))
        (quotientPicardSection (J.over V)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
          ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
          ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
          ((compSuccThree J f d T).obj a) ((compSuccThree J f d T).obj b) W
          ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op W)
            (overmapOfSection J f
              ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
              ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
              ((compFwdU J f d T).obj a) W
              (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a
                ((overMapSliceForward f T).obj W) p)))
          ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op W)
            (overmapOfSection J f
              ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
              ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
              ((compFwdU J f d T).obj b) W
              (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b
                ((overMapSliceForward f T).obj W) q)))) =
      quotientPicardSection (J.over V)
        ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} V).map d.hom) T
        ((compFwdV J d T).obj a) ((compFwdV J d T).obj b) W
        (((θ.hom.app a).toIso.hom.hom.hom.app (op W))
          ((((compSuccTwo J f d T).obj a).torsor.toMap (compToMapC J f d T)).hom.app (op W)
            (overmapOfSection J f
              ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
              ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
              ((compFwdU J f d T).obj a) W
              (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) a
                ((overMapSliceForward f T).obj W) p))))
        (((θ.hom.app b).toIso.hom.hom.hom.app (op W))
          ((((compSuccTwo J f d T).obj b).torsor.toMap (compToMapC J f d T)).hom.app (op W)
            (overmapOfSection J f
              ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
              ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
              ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
              ((compFwdU J f d T).obj b) W
              (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) b
                ((overMapSliceForward f T).obj W) q)))) :=
    ((quotientPicardSection_spec (J.over V)
      ((J.overPullback AddCommGrpCat.{w} V).obj d.left)
      ((J.overPullback AddCommGrpCat.{w} V).obj d.right)
      ((J.overPullback AddCommGrpCat.{w} V).map d.hom)).1 T).2.2.2.2.2.2.2.2
      (θ.hom.app a) (θ.hom.app b) W _ _
  rw [app_comp, app_comp, hlhs, hθ (a ⊗ b) W, hred_ab]
  rw [h3, hθ a W, hθ b W, hred_a, hred_b, hmu4]

/-- The fibre comparison `θ` for successive versus direct restriction is monoidal for the
chosen braided structures on the three successive factors and the direct factor. -/
public theorem quotientPicard_overmapComposite_thetaMonoidal
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V)
    {Fc : QuotientObject.MonoidalStackMorphism (J.over V)
      (compPullVU J f d).left (compPullVU J f d).right
      (compPullV J V d).left (compPullV J V d).right
      (compPullVU J f d).hom (compPullV J V d).hom
      (fun Y => quotientPicardMonoidal (J.over V) (compPullVU J f d) ⟨op Y⟩)
      (fun Y => quotientPicardMonoidal (J.over V) (compPullV J V d) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over V) (compPullVU J f d) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over V) (compPullV J V d) ⟨op Y⟩)}
    (hFcComp : QuotientObject.MonoidalStackMorphism.fiberCompatible
      (compPullVU J f d).hom (compPullV J V d).hom Fc) :
    letI : MonoidalCategory (compSrcQuot J d T) :=
      (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (compMidUQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (compMidVQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).monoidal ⟨op T⟩
    letI : MonoidalCategory (compTgtQuot J d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).monoidal ⟨op T⟩
    letI : SymmetricCategory (compSrcQuot J d T) :=
      (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (compMidUQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (compMidVQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).symmetric ⟨op T⟩
    letI : SymmetricCategory (compTgtQuot J d T) :=
      (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).symmetric ⟨op T⟩
    letI : BraidedCategory (compSrcQuot J d T) :=
      (inferInstance : SymmetricCategory (compSrcQuot J d T)).toBraidedCategory
    letI : BraidedCategory (compMidUQuot J f d T) :=
      (inferInstance : SymmetricCategory (compMidUQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (compMidVQuot J f d T) :=
      (inferInstance : SymmetricCategory (compMidVQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (compTgtQuot J d T) :=
      (inferInstance : SymmetricCategory (compTgtQuot J d T)).toBraidedCategory
    ∀ (θ : compSuccThree J f d T ≅ compFwdV J d T),
      (∀ (x : compSrcQuot J d T) (W : Over T)
        (q : ((compSuccTwo J f d T).obj x).torsor.sheaf.obj.obj (op W)),
        (θ.hom.app x).toIso.hom.hom.hom.app (op W)
            ((((compSuccTwo J f d T).obj x).torsor.toMap (compToMapC J f d T)).hom.app (op W) q) =
          fwdOfSection J d.left d.right d.hom V T x W
            (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
              ((overMapSliceForward f T).obj W)
              (overmapSection J f
                ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
                ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
                ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
                ((compFwdU J f d T).obj x) W q))) →
    ∀ (B1 : (compFwdU J f d T).Braided),
      HEq (quotientPicard_sliceBraidedSel J U d (Over.mk (T.hom ≫ f))) B1 →
    ∀ (B2 : (compOvermap J f d T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f
        ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
        ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T) B2 →
    ∀ (B3 : (compPushC J f d T).Braided),
      HEq B3 (Fc.fiber (compCanonIso J f d).left (compCanonIso J f d).right
        (compCanonIso J f d).w.symm T) →
    ∀ (B4 : (compFwdV J d T).Braided),
      HEq (quotientPicard_sliceBraidedSel J V d T) B4 →
    letI : (compFwdU J f d T).LaxMonoidal := B1.toMonoidal.toLaxMonoidal
    letI : (compOvermap J f d T).LaxMonoidal := B2.toMonoidal.toLaxMonoidal
    letI : (compPushC J f d T).LaxMonoidal := B3.toMonoidal.toLaxMonoidal
    letI : (compFwdV J d T).LaxMonoidal := B4.toMonoidal.toLaxMonoidal
    NatTrans.IsMonoidal θ.hom := by
  intro θ hθ B1 hB1 B2 hB2 B3 hB3 B4 hB4
  let _ : MonoidalCategory (compSrcQuot J d T) :=
    (PicardStackDiagram.ofArrow J d).monoidal ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : MonoidalCategory (compMidUQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : MonoidalCategory (compMidVQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).monoidal ⟨op T⟩
  let _ : MonoidalCategory (compTgtQuot J d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).monoidal ⟨op T⟩
  let _ : SymmetricCategory (compSrcQuot J d T) :=
    (PicardStackDiagram.ofArrow J d).symmetric ((Over.forget V).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : SymmetricCategory (compMidUQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) (compPullU J U d)).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  let _ : SymmetricCategory (compMidVQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullVU J f d)).symmetric ⟨op T⟩
  let _ : SymmetricCategory (compTgtQuot J d T) :=
    (PicardStackDiagram.ofArrow (J.over V) (compPullV J V d)).symmetric ⟨op T⟩
  let _ : BraidedCategory (compSrcQuot J d T) :=
    (inferInstance : SymmetricCategory (compSrcQuot J d T)).toBraidedCategory
  let _ : BraidedCategory (compMidUQuot J f d T) :=
    (inferInstance : SymmetricCategory (compMidUQuot J f d T)).toBraidedCategory
  let _ : BraidedCategory (compMidVQuot J f d T) :=
    (inferInstance : SymmetricCategory (compMidVQuot J f d T)).toBraidedCategory
  let _ : BraidedCategory (compTgtQuot J d T) :=
    (inferInstance : SymmetricCategory (compTgtQuot J d T)).toBraidedCategory
  let _ : (compFwdU J f d T).LaxMonoidal := B1.toMonoidal.toLaxMonoidal
  let _ : (compOvermap J f d T).LaxMonoidal := B2.toMonoidal.toLaxMonoidal
  let _ : (compPushC J f d T).LaxMonoidal := B3.toMonoidal.toLaxMonoidal
  let _ : (compFwdV J d T).Monoidal := B4.toMonoidal
  have hB3' := hB3.trans (hFcComp.2.1 (compCanonIso J f d).left (compCanonIso J f d).right
    (compCanonIso J f d).w.symm T)
  exact Stacks.CategoryTheory.NatTrans.isMonoidal_of_tensor θ.hom (fun a b =>
    quotientPicard_overmapComposite_local_ext J f d T a b
      (quotientPicard_overmapComposite_pointwise J f d T θ hθ B1 hB1 B2 hB2 B3 hB3' B4 hB4 a b))

/-- A comparison `θ : P₁ ⋙ P₂ ⋙ P₃ ≅ Q` conjugated by identifications of a left-associated
four-fold composite `((a₀ ≫ a₁) ≫ a₂) ≫ a₃` (with `a₀ = 𝟙 A` carrying the identity braided
structure) and a single arrow `b = Q` is monoidal whenever `θ.hom` is monoidal for all
braided structures on `P₁, P₂, P₃, Q` heterogeneously equal to the given ones. -/
public theorem isMonoidal_conj_four_one {A B₁ B₂ Z : Cat.{v', u'}}
    {mA : MonoidalCategory A} {mB₁ : MonoidalCategory B₁} {mB₂ : MonoidalCategory B₂}
    {mZ : MonoidalCategory Z} {bA : BraidedCategory A} {bB₁ : BraidedCategory B₁}
    {bB₂ : BraidedCategory B₂} {bZ : BraidedCategory Z}
    {a₀ : A ⟶ A} {a₁ : A ⟶ B₁} {a₂ : B₁ ⟶ B₂} {a₃ : B₂ ⟶ Z} {b : A ⟶ Z}
    {P₁ : A ⥤ B₁} {P₂ : B₁ ⥤ B₂} {P₃ : B₂ ⥤ Z} {Q : A ⥤ Z}
    (h₀ : a₀ = (𝟭 A).toCatHom) (h₁ : a₁ = P₁.toCatHom) (h₂ : a₂ = P₂.toCatHom)
    (h₃ : a₃ = P₃.toCatHom) (hD : b = Q.toCatHom)
    (hF : ((a₀ ≫ a₁) ≫ a₂) ≫ a₃ = (P₁ ⋙ P₂ ⋙ P₃).toCatHom)
    (i₀ : a₀.toFunctor.Braided) (hi₀ : HEq i₀ (inferInstance : (𝟭 A).Braided))
    (i₁ : a₁.toFunctor.Braided) (i₂ : a₂.toFunctor.Braided) (i₃ : a₃.toFunctor.Braided)
    (iD : b.toFunctor.Braided)
    (θ : P₁ ⋙ P₂ ⋙ P₃ ≅ Q)
    (hθ : ∀ (j₁ : P₁.Braided) (j₂ : P₂.Braided) (j₃ : P₃.Braided) (jD : Q.Braided),
      HEq i₁ j₁ → HEq i₂ j₂ → HEq i₃ j₃ → HEq iD jD →
      letI : P₁.LaxMonoidal := j₁.toMonoidal.toLaxMonoidal
      letI : P₂.LaxMonoidal := j₂.toMonoidal.toLaxMonoidal
      letI : P₃.LaxMonoidal := j₃.toMonoidal.toLaxMonoidal
      letI : Q.LaxMonoidal := jD.toMonoidal.toLaxMonoidal
      NatTrans.IsMonoidal θ.hom) :
    letI : (a₀ ≫ a₁).toFunctor.Braided :=
      letI := i₀; letI := i₁; (inferInstance : (a₀.toFunctor ⋙ a₁.toFunctor).Braided)
    letI : ((a₀ ≫ a₁) ≫ a₂).toFunctor.Braided :=
      letI := i₂; (inferInstance : ((a₀ ≫ a₁).toFunctor ⋙ a₂.toFunctor).Braided)
    letI : (((a₀ ≫ a₁) ≫ a₂) ≫ a₃).toFunctor.Braided :=
      letI := i₃; (inferInstance : (((a₀ ≫ a₁) ≫ a₂).toFunctor ⋙ a₃.toFunctor).Braided)
    letI : b.toFunctor.Braided := iD
    NatTrans.IsMonoidal (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom hD.symm).toNatTrans := by
  subst h₀ h₁ h₂ h₃ hD
  obtain rfl := eq_of_heq hi₀
  have hθ' := hθ i₁ i₂ i₃ iD HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  let _ : MonoidalCategory A := mA
  let _ : MonoidalCategory B₁ := mB₁
  let _ : MonoidalCategory B₂ := mB₂
  let _ : MonoidalCategory Z := mZ
  let _ : BraidedCategory A := bA
  let _ : BraidedCategory B₁ := bB₁
  let _ : BraidedCategory B₂ := bB₂
  let _ : BraidedCategory Z := bZ
  let _ : P₁.Braided := i₁
  let _ : P₂.Braided := i₂
  let _ : P₃.Braided := i₃
  let _ : Q.Braided := iD
  let _ : (𝟭 A ⋙ P₁).Braided := inferInstance
  let _ : ((𝟭 A ⋙ P₁) ⋙ P₂).Braided := inferInstance
  let _ : (((𝟭 A ⋙ P₁) ⋙ P₂) ⋙ P₃).Braided := inferInstance
  have hunit := hθ'.unit
  have htensor := hθ'.tensor
  show @NatTrans.IsMonoidal _ _ mA _ _ mZ (((𝟭 A ⋙ P₁) ⋙ P₂) ⋙ P₃) Q
    (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans _ _
  constructor
  · change Functor.LaxMonoidal.ε (((𝟭 A ⋙ P₁) ⋙ P₂) ⋙ P₃) ≫
        (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans.app (𝟙_ A) =
      Functor.LaxMonoidal.ε Q
    simpa [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε, Functor.map_id, Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.assoc] using hunit
  · intro X Y
    change Functor.LaxMonoidal.μ (((𝟭 A ⋙ P₁) ⋙ P₂) ⋙ P₃) X Y ≫
        (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans.app (X ⊗ Y) =
      ((eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans.app X ⊗ₘ
        (eqToHom hF ≫ (Cat.Hom.isoMk θ).hom ≫ eqToHom rfl).toNatTrans.app Y) ≫
        Functor.LaxMonoidal.μ Q X Y
    simpa [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Functor.map_id, Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.assoc] using htensor X Y

end HodgeAtoms.Stack
