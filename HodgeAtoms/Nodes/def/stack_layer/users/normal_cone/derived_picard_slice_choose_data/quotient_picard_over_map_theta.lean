module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.ofArrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.local_additivity
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_generator
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

noncomputable section

variable {C : Type u} [Category.{v} C]

/-- The object of `C/U` obtained by postcomposing `T : C/V` with `f : V ⟶ U`. -/
public abbrev overmapBasePoint {U V : C} (f : V ⟶ U) (T : Over V) : Over U :=
  Over.mk (T.hom ≫ f)

/-- Pullback of sheaves of abelian groups along `f : V ⟶ U`. -/
public abbrev overmapPull (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U) :=
  J.overMapPullback AddCommGrpCat.{w} f

/-- Quotient objects on `C/U` at `Over.mk (T.hom ≫ f)`. -/
public abbrev overmapSrcQuot (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V) :=
  sliceQuotientObjects (J.over U) a.left a.right a.hom (Over.mk (T.hom ≫ f))

/-- Quotient objects on `C/V` at `T` for the sheaves pulled back along `f`. -/
public abbrev overmapTgtQuot (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V) :=
  sliceQuotientObjects (J.over V)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj a.left)
    ((J.overMapPullback AddCommGrpCat.{w} f).obj a.right)
    ((J.overMapPullback AddCommGrpCat.{w} f).map a.hom) T

instance {J : GrothendieckTopology C} {U V : C} (f : V ⟶ U)
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V) :
    Category (overmapSrcQuot J f a T) := by
  unfold overmapSrcQuot
  infer_instance

instance {J : GrothendieckTopology C} {U V : C} (f : V ⟶ U)
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V) :
    Category (overmapTgtQuot J f a T) := by
  unfold overmapTgtQuot
  infer_instance

/-- `overmapFunctor` at an arrow of sheaves on `C/U`. -/
public abbrev overmapAt (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V) :
    overmapSrcQuot J f a T ⥤ overmapTgtQuot J f a T :=
  overmapFunctor J f a.left a.right a.hom T

/-- `overmapOfSection` at an arrow of sheaves on `C/U`. -/
public abbrev overmapOfAt (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V)
    (x : overmapSrcQuot J f a T) (W : Over T)
    (p : x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))) :
    ((overmapAt J f a T).obj x).torsor.sheaf.obj.obj (op W) :=
  overmapOfSection J f a.left a.right a.hom T x W p

/-- `overmapSection` at an arrow of sheaves on `C/U`. -/
public abbrev overmapSecAt (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    (a : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V)
    (x : overmapSrcQuot J f a T) (W : Over T)
    (p : ((overmapAt J f a T).obj x).torsor.sheaf.obj.obj (op W)) :
    x.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)) :=
  overmapSection J f a.left a.right a.hom T x W p

/-- Slice push-forward of a square after pullback along `f`, at `T`. -/
public abbrev overmapSqPush (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V)
    [HasWeakSheafify ((J.over V).over T) (Type w)]
    [((J.over V).over T).WEqualsLocallyBijective (Type w)] :
    overmapTgtQuot J f d T ⥤ overmapTgtQuot J f e T :=
  QuotientObject.slicePushforward
    ((J.overMapPullback AddCommGrpCat.{w} f).map sq.left)
    ((J.overMapPullback AddCommGrpCat.{w} f).map sq.right)
    (((J.overMapPullback AddCommGrpCat.{w} f).map_commSq (CommSq.mk sq.w.symm)).w) T

/-- Slice push-forward of a square on `C/U`, at `Over.mk (T.hom ≫ f)`. -/
public abbrev overmapBasePush (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V)
    [HasWeakSheafify ((J.over U).over (Over.mk (T.hom ≫ f))) (Type w)]
    [((J.over U).over (Over.mk (T.hom ≫ f))).WEqualsLocallyBijective (Type w)] :
    overmapSrcQuot J f d T ⥤ overmapSrcQuot J f e T :=
  QuotientObject.slicePushforward sq.left sq.right sq.w.symm (Over.mk (T.hom ≫ f))

/-- Forward along `f` at `T`, then the pulled slice push-forward. -/
public abbrev overmapThenPush (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V)
    [HasWeakSheafify ((J.over V).over T) (Type w)]
    [((J.over V).over T).WEqualsLocallyBijective (Type w)] :
    overmapSrcQuot J f d T ⥤ overmapTgtQuot J f e T :=
  overmapAt J f d T ⋙ overmapSqPush J f sq T

/-- Slice push-forward on `C/U`, then forward along `f` at `T`. -/
public abbrev overmapPushThen (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V)
    [HasWeakSheafify ((J.over U).over (Over.mk (T.hom ≫ f))) (Type w)]
    [((J.over U).over (Over.mk (T.hom ≫ f))).WEqualsLocallyBijective (Type w)] :
    overmapSrcQuot J f d T ⥤ overmapTgtQuot J f e T :=
  overmapBasePush J f sq T ⋙ overmapAt J f e T

end


theorem quotientPicard_overmapPushforward_fwdMu
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})) (T : Over V) :
    letI : MonoidalCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory
        (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
    letI : SymmetricCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory
        (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
    letI : BraidedCategory (overmapSrcQuot J f e T) :=
      (inferInstance : SymmetricCategory
        (overmapSrcQuot J f e T)).toBraidedCategory
    letI : BraidedCategory
        (overmapTgtQuot J f e T) :=
      (inferInstance : SymmetricCategory
        (overmapTgtQuot J f e T)).toBraidedCategory
    ∀ (Bfe : (overmapAt J f e T).Braided),
      HEq (Classical.choose (quotientPicard_overmapBraided J f e.left e.right e.hom T)) Bfe →
    ∀ (a' b' : overmapSrcQuot J f e T) (W : Over T)
      (p' : a'.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)))
      (q' : b'.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))),
      ((@CategoryTheory.Functor.LaxMonoidal.μ _ _ _ _ _ _ _ Bfe.toMonoidal.toLaxMonoidal
          a' b').toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right))
          ((overmapPull J f).map e.hom) T
          ((overmapAt J f e T).obj a')
          ((overmapAt J f e T).obj b') W
          (overmapOfAt J f e T a' W p')
          (overmapOfAt J f e T b' W q')))
      = overmapOfAt J f e T (a' ⊗ b') W
          (quotientPicardSection (J.over U) e.left e.right e.hom (overmapBasePoint f T) a' b'
            ((overMapSliceForward f T).obj W) p' q') := by
  intro Bfe hBfe a' b' W p' q'
  exact Classical.choose_spec (quotientPicard_overmapBraided J f e.left e.right e.hom T)
    Bfe hBfe a' b' W p' q'

theorem quotientPicard_overmapPushforward_tensor_rhs
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V) :
    letI : MonoidalCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory
        (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
    letI : MonoidalCategory
        (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
    letI : SymmetricCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric
        ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory
        (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
    letI : SymmetricCategory
        (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V)
        ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
    letI : BraidedCategory (overmapSrcQuot J f d T) :=
      (inferInstance : SymmetricCategory
        (overmapSrcQuot J f d T)).toBraidedCategory
    letI : BraidedCategory
        (overmapTgtQuot J f d T) :=
      (inferInstance : SymmetricCategory
        (overmapTgtQuot J f d T)).toBraidedCategory
    letI : BraidedCategory
        (overmapTgtQuot J f e T) :=
      (inferInstance : SymmetricCategory
        (overmapTgtQuot J f e T)).toBraidedCategory
    ∀ (Bfd : (overmapAt J f d T).Braided),
      HEq (Classical.choose (quotientPicard_overmapBraided J f d.left d.right d.hom T)) Bfd →
    ∀ (BpU : (overmapSqPush J f sq T).Braided),
      HEq BpU (Classical.choose (QuotientObject.pushforward_local_additive
        (J := J.over V) (d := (overmapPull J f).map d.hom)
        (d' := (overmapPull J f).map e.hom) T
        (((J.over V).overPullback AddCommGrpCat.{w} T).map
          ((overmapPull J f).map sq.left)) 0
        (((J.over V).overPullback AddCommGrpCat.{w} T).map
          ((overmapPull J f).map sq.right)) 0
        ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
          ((overmapPull J f).map_commSq (CommSq.mk sq.w.symm))).w)
        ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    letI : (overmapAt J f d T).LaxMonoidal :=
      Bfd.toMonoidal.toLaxMonoidal
    letI : (overmapSqPush J f sq T).LaxMonoidal :=
      BpU.toMonoidal.toLaxMonoidal
    ∀ (a b : overmapSrcQuot J f d T) (W : Over T)
      (p : a.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W)))
      (q : b.torsor.sheaf.obj.obj (op ((overMapSliceForward f T).obj W))),
      (Functor.LaxMonoidal.μ
          (overmapThenPush J f sq T)
          a b).toIso.hom.hom.hom.app (op W)
        (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right))
          ((overmapPull J f).map e.hom) T
          ((overmapThenPush J f sq T).obj a)
          ((overmapThenPush J f sq T).obj b)
          W
          ((((overmapAt J f d T).obj a).torsor.toMap
            ((abelianSheafToGrpSheaf ((J.over V).over T)).map
              (((J.over V).overPullback AddCommGrpCat.{w} T).map
                ((overmapPull J f).map sq.left)))).hom.app (op W)
            (overmapOfAt J f d T a W p))
          ((((overmapAt J f d T).obj b).torsor.toMap
            ((abelianSheafToGrpSheaf ((J.over V).over T)).map
              (((J.over V).overPullback AddCommGrpCat.{w} T).map
                ((overmapPull J f).map sq.left)))).hom.app (op W)
            (overmapOfAt J f d T b W q)))
      = (((overmapAt J f d T).obj (a ⊗ b)).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over V).over T)).map
            (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((overmapPull J f).map sq.left)))).hom.app (op W)
          (overmapOfAt J f d T (a ⊗ b) W
            (quotientPicardSection (J.over U) d.left d.right d.hom (overmapBasePoint f T) a b
              ((overMapSliceForward f T).obj W) p q)) := by
  intro Bfd hBfd BpU hBpU a b W p q
  letI : MonoidalCategory (overmapSrcQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) d).monoidal
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory
      (overmapTgtQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
  letI : MonoidalCategory
      (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
  letI : SymmetricCategory (overmapSrcQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) d).symmetric
      ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory
      (overmapTgtQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
  letI : SymmetricCategory
      (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V)
      ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
  letI : BraidedCategory (overmapSrcQuot J f d T) :=
    (inferInstance : SymmetricCategory
      (overmapSrcQuot J f d T)).toBraidedCategory
  letI : BraidedCategory
      (overmapTgtQuot J f d T) :=
    (inferInstance : SymmetricCategory
      (overmapTgtQuot J f d T)).toBraidedCategory
  letI : BraidedCategory
      (overmapTgtQuot J f e T) :=
    (inferInstance : SymmetricCategory
      (overmapTgtQuot J f e T)).toBraidedCategory
  have hBpUeq : BpU = Classical.choose (QuotientObject.pushforward_local_additive
      (J := J.over V) (d := (overmapPull J f).map d.hom)
      (d' := (overmapPull J f).map e.hom) T
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((overmapPull J f).map sq.left)) 0
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((overmapPull J f).map sq.right)) 0
      ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
        ((overmapPull J f).map_commSq (CommSq.mk sq.w.symm))).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1 := eq_of_heq hBpU
  subst hBpUeq
  letI : (overmapAt J f d T).LaxMonoidal :=
    Bfd.toMonoidal.toLaxMonoidal
  letI : (overmapSqPush J f sq T).LaxMonoidal :=
    (Classical.choose (QuotientObject.pushforward_local_additive
      (J := J.over V) (d := (overmapPull J f).map d.hom)
      (d' := (overmapPull J f).map e.hom) T
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((overmapPull J f).map sq.left)) 0
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((overmapPull J f).map sq.right)) 0
      ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
        ((overmapPull J f).map_commSq (CommSq.mk sq.w.symm))).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1).toMonoidal.toLaxMonoidal
  have app_comp : ∀ {x' y' z' : overmapTgtQuot J f e T} (φ : x' ⟶ y') (ψ : y' ⟶ z')
      (s : x'.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) s =
        (ψ.toIso.hom.hom.hom.app (op W)) ((φ.toIso.hom.hom.hom.app (op W)) s) := by
    intro x' y' z' φ ψ s
    rfl
  have hμcomp := CategoryTheory.Functor.LaxMonoidal.comp_μ
    (overmapAt J f d T)
    (overmapSqPush J f sq T) a b
  have h_push := QuotientObject.pushforward_generator (J := J.over V) T
    (((J.over V).overPullback AddCommGrpCat.{w} T).map
      ((overmapPull J f).map sq.left))
    (((J.over V).overPullback AddCommGrpCat.{w} T).map
      ((overmapPull J f).map sq.right))
    ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
      ((overmapPull J f).map_commSq (CommSq.mk sq.w.symm))).w)
    ((overmapAt J f d T).obj a)
    ((overmapAt J f d T).obj b) W
    (overmapOfAt J f d T a W p)
    (overmapOfAt J f d T b W q)
  have h_push' : ((Functor.LaxMonoidal.μ (overmapSqPush J f sq T)
        ((overmapAt J f d T).obj a)
        ((overmapAt J f d T).obj b)).toIso.hom.hom.hom.app (op W))
      (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right))
        ((overmapPull J f).map e.hom) T
        ((overmapThenPush J f sq T).obj a)
        ((overmapThenPush J f sq T).obj b)
        W
        ((((overmapAt J f d T).obj a).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over V).over T)).map
            (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((overmapPull J f).map sq.left)))).hom.app (op W)
          (overmapOfAt J f d T a W p))
        ((((overmapAt J f d T).obj b).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over V).over T)).map
            (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((overmapPull J f).map sq.left)))).hom.app (op W)
          (overmapOfAt J f d T b W q)))
    = ((((overmapAt J f d T).obj a) ⊗
          ((overmapAt J f d T).obj b)).torsor.toMap
        ((abelianSheafToGrpSheaf ((J.over V).over T)).map
          (((J.over V).overPullback AddCommGrpCat.{w} T).map
            ((overmapPull J f).map sq.left)))).hom.app (op W)
        (quotientPicardSection (J.over V) (((overmapPull J f).obj d.left)) (((overmapPull J f).obj d.right))
          ((overmapPull J f).map d.hom) T
          ((overmapAt J f d T).obj a)
          ((overmapAt J f d T).obj b) W
          (overmapOfAt J f d T a W p)
          (overmapOfAt J f d T b W q)) := h_push
  have hmap : ∀ (s : (((overmapAt J f d T).obj a) ⊗
        ((overmapAt J f d T).obj b)).torsor.sheaf.obj.obj (op W)),
      ((overmapSqPush J f sq T).map
        (Functor.LaxMonoidal.μ (overmapAt J f d T) a b)).toIso.hom.hom.hom.app
          (op W)
        (((((overmapAt J f d T).obj a) ⊗
            ((overmapAt J f d T).obj b)).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over V).over T)).map
            (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((overmapPull J f).map sq.left)))).hom.app (op W) s)
      = (((overmapAt J f d T).obj (a ⊗ b)).torsor.toMap
          ((abelianSheafToGrpSheaf ((J.over V).over T)).map
            (((J.over V).overPullback AddCommGrpCat.{w} T).map
              ((overmapPull J f).map sq.left)))).hom.app (op W)
          ((Functor.LaxMonoidal.μ (overmapAt J f d T) a b).toIso.hom.hom.hom.app
            (op W) s) := by
    intro s
    exact congrFun (congrArg (fun k => k.hom.app (op W))
      (QuotientIso.pushforwardCarrierMap_toMap
        (((J.over V).overPullback AddCommGrpCat.{w} T).map
          ((overmapPull J f).map sq.left))
        (Functor.LaxMonoidal.μ (overmapAt J f d T) a b))) s
  have h_fwd := quotientPicard_overmapPushforward_fwdMu J f d T Bfd hBfd a b W p q
  have h_fwd' : (Functor.LaxMonoidal.μ (overmapAt J f d T) a b).toIso.hom.hom.hom.app
        (op W)
        (quotientPicardSection (J.over V) (((overmapPull J f).obj d.left)) (((overmapPull J f).obj d.right))
          ((overmapPull J f).map d.hom) T
          ((overmapAt J f d T).obj a)
          ((overmapAt J f d T).obj b) W
          (overmapOfAt J f d T a W p)
          (overmapOfAt J f d T b W q))
      = overmapOfAt J f d T (a ⊗ b) W
          (quotientPicardSection (J.over U) d.left d.right d.hom (overmapBasePoint f T) a b
            ((overMapSliceForward f T).obj W) p q) := h_fwd
  rw [hμcomp, app_comp, h_push', hmap, h_fwd']

theorem thetaMonoidal_local_ext
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V) :
    letI : MonoidalCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
    ∀ (a b : overmapSrcQuot J f d T) {z : overmapTgtQuot J f e T}
    {φ ψ : ((overmapThenPush J f sq T)).obj a ⊗ ((overmapThenPush J f sq T)).obj b ⟶ z},
    (∀ (W : Over T) (s : ((overmapAt J f d T).obj a).torsor.sheaf.obj.obj (op W))
      (t : ((overmapAt J f d T).obj b).torsor.sheaf.obj.obj (op W)),
      φ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right)) ((overmapPull J f).map e.hom) T (((overmapThenPush J f sq T)).obj a) (((overmapThenPush J f sq T)).obj b) W ((((overmapAt J f d T).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (s)) ((((overmapAt J f d T).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (t))) =
        ψ.toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right)) ((overmapPull J f).map e.hom) T (((overmapThenPush J f sq T)).obj a) (((overmapThenPush J f sq T)).obj b) W ((((overmapAt J f d T).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (s)) ((((overmapAt J f d T).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (t)))) →
    φ = ψ := by
  letI : MonoidalCategory (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
  intro a b z φ ψ test
  apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
  ext X x
  apply (z.torsor.sheaf.property.isSheafFor _
    (((J.over V).over T).intersection_covering
      (((overmapAt J f d T).obj a).torsor.coversTop X.unop)
      (((overmapAt J f d T).obj b).torsor.coversTop X.unop))).isSeparatedFor.ext
  rintro Z k ⟨⟨⟨X1, ⟨s⟩⟩, ⟨i⟩⟩, ⟨⟨Y2, ⟨t⟩⟩, ⟨j⟩⟩⟩
  change z.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X x) =
    z.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X x)
  rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
  have hq := test Z (((overmapAt J f d T).obj a).torsor.sheaf.obj.map i.op s)
    (((overmapAt J f d T).obj b).torsor.sheaf.obj.map j.op t)
  obtain ⟨a0, ha⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf ((J.over V).over T)).obj
      ((((overmapPull J f).obj e.left)).over T)).obj.obj (op Z))
    (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right)) ((overmapPull J f).map e.hom) T (((overmapThenPush J f sq T)).obj a) (((overmapThenPush J f sq T)).obj b) Z ((((overmapAt J f d T).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op Z) (((overmapAt J f d T).obj a).torsor.sheaf.obj.map i.op s)) ((((overmapAt J f d T).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op Z) (((overmapAt J f d T).obj b).torsor.sheaf.obj.map j.op t)))
    ((((overmapThenPush J f sq T)).obj a ⊗ ((overmapThenPush J f sq T)).obj b).torsor.sheaf.obj.map k.op x)
  change φ.toIso.hom.hom.hom.app (op Z) _ = ψ.toIso.hom.hom.hom.app (op Z) _
  rw [← ha, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul, hq]

theorem thetaMonoidal_pointwise
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V) :
    letI : MonoidalCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
    letI : MonoidalCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
    letI : SymmetricCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
    letI : SymmetricCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
    letI : BraidedCategory (overmapSrcQuot J f d T) :=
      (inferInstance : SymmetricCategory (overmapSrcQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (overmapSrcQuot J f e T) :=
      (inferInstance : SymmetricCategory (overmapSrcQuot J f e T)).toBraidedCategory
    letI : BraidedCategory (overmapTgtQuot J f d T) :=
      (inferInstance : SymmetricCategory (overmapTgtQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (overmapTgtQuot J f e T) :=
      (inferInstance : SymmetricCategory (overmapTgtQuot J f e T)).toBraidedCategory
    ∀ (θ : (overmapThenPush J f sq T) ≅ (overmapPushThen J f sq T)),
      (∀ (x : overmapSrcQuot J f d T) (W : Over T)
        (q : ((overmapAt J f d T).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ.hom.app x).toIso.hom.hom.hom.app (op W) ((((overmapAt J f d T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (q))) =
          overmapOfAt J f e T ((overmapBasePush J f sq T).obj x) W (((x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (overmapSecAt J f d T x W q))) →
    ∀ (Bfd : (overmapAt J f d T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f d.left d.right d.hom T) Bfd →
    ∀ (BpU : (overmapSqPush J f sq T).Braided),
      HEq BpU (Classical.choose (QuotientObject.pushforward_local_additive
      (J := J.over V) (d := (overmapPull J f).map d.hom)
      (d' := (overmapPull J f).map e.hom) T
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((overmapPull J f).map sq.left)) 0
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((overmapPull J f).map sq.right)) 0
      ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
        ((overmapPull J f).map_commSq (CommSq.mk sq.w.symm))).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    ∀ (BpL : (overmapBasePush J f sq T).Braided),
      HEq BpL (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d.hom) (d' := e.hom) (overmapBasePoint f T)
      (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left) 0
      (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.right) 0
      ((((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map_commSq (CommSq.mk sq.w.symm)).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    ∀ (Bfe : (overmapAt J f e T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f e.left e.right e.hom T) Bfe →
    letI : (overmapAt J f d T).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
    letI : (overmapSqPush J f sq T).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
    letI : (overmapBasePush J f sq T).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
    letI : (overmapAt J f e T).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
    ∀ a b : overmapSrcQuot J f d T, ∀ (W : Over T)
      (s : ((overmapAt J f d T).obj a).torsor.sheaf.obj.obj (op W))
      (t : ((overmapAt J f d T).obj b).torsor.sheaf.obj.obj (op W)),
      (Functor.LaxMonoidal.μ (overmapThenPush J f sq T) a b ≫ θ.hom.app (a ⊗ b)).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right)) ((overmapPull J f).map e.hom) T (((overmapThenPush J f sq T)).obj a) (((overmapThenPush J f sq T)).obj b) W ((((overmapAt J f d T).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (s)) ((((overmapAt J f d T).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (t))) =
        ((θ.hom.app a ⊗ₘ θ.hom.app b) ≫ Functor.LaxMonoidal.μ (overmapPushThen J f sq T) a b).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right)) ((overmapPull J f).map e.hom) T (((overmapThenPush J f sq T)).obj a) (((overmapThenPush J f sq T)).obj b) W ((((overmapAt J f d T).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (s)) ((((overmapAt J f d T).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (t))) := by
  intro θ hθ Bfd hBfd' BpU hBpU' BpL hBpL' Bfe hBfe
  letI : MonoidalCategory (overmapSrcQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) d).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory (overmapSrcQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over U) e).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory (overmapTgtQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
  letI : MonoidalCategory (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
  letI : SymmetricCategory (overmapSrcQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) d).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory (overmapSrcQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over U) e).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory (overmapTgtQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
  letI : SymmetricCategory (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
  letI : BraidedCategory (overmapSrcQuot J f d T) :=
    (inferInstance : SymmetricCategory (overmapSrcQuot J f d T)).toBraidedCategory
  letI : BraidedCategory (overmapSrcQuot J f e T) :=
    (inferInstance : SymmetricCategory (overmapSrcQuot J f e T)).toBraidedCategory
  letI : BraidedCategory (overmapTgtQuot J f d T) :=
    (inferInstance : SymmetricCategory (overmapTgtQuot J f d T)).toBraidedCategory
  letI : BraidedCategory (overmapTgtQuot J f e T) :=
    (inferInstance : SymmetricCategory (overmapTgtQuot J f e T)).toBraidedCategory
  letI : (overmapAt J f d T).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
  letI : (overmapSqPush J f sq T).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
  letI : (overmapBasePush J f sq T).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
  letI : (overmapAt J f e T).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
  -- composition of section maps in the target fibre
  have app_comp : ∀ {x' y' z' : overmapTgtQuot J f e T} (φ : x' ⟶ y') (ψ : y' ⟶ z') (W : Over T)
      (s : x'.torsor.sheaf.obj.obj (op W)),
      ((φ ≫ ψ).toIso.hom.hom.hom.app (op W)) s =
        (ψ.toIso.hom.hom.hom.app (op W)) ((φ.toIso.hom.hom.hom.app (op W)) s) := by
    intro x' y' z' φ ψ W s
    rfl
  intro a b W s t
  obtain ⟨p, rfl⟩ : ∃ p, overmapOfAt J f d T (a) W (p) = s :=
    ⟨_, overmapOfSection_overmapSection J f d.left d.right d.hom T a W s⟩
  obtain ⟨q, rfl⟩ : ∃ q, overmapOfAt J f d T (b) W (q) = t :=
    ⟨_, overmapOfSection_overmapSection J f d.left d.right d.hom T b W t⟩
  rw [app_comp, app_comp]
  have hBfd'' := (heq_of_eq (quotientPicard_overmapBraidedSel_eq J f d.left d.right d.hom T)).symm.trans hBfd'
  have h1 := quotientPicard_overmapPushforward_tensor_rhs J f sq T Bfd hBfd'' BpU hBpU' a b W p q
  rw [h1]
  have h2 := hθ (a ⊗ b) W (overmapOfAt J f d T (a ⊗ b) W (quotientPicardSection (J.over U) d.left d.right d.hom (overmapBasePoint f T) (a) (b) ((overMapSliceForward f T).obj W) (p) (q)))
  have hred : overmapSecAt J f d T (a ⊗ b) W
      (overmapOfAt J f d T (a ⊗ b) W (quotientPicardSection (J.over U) d.left d.right d.hom (overmapBasePoint f T) (a) (b) ((overMapSliceForward f T).obj W) (p) (q))) = quotientPicardSection (J.over U) d.left d.right d.hom (overmapBasePoint f T) (a) (b) ((overMapSliceForward f T).obj W) (p) (q) :=
    overmapSection_overmapOfSection J f d.left d.right d.hom T (a ⊗ b) W _
  rw [h2, hred]
  have h3 := ((quotientPicardSection_spec (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right))
    ((overmapPull J f).map e.hom)).1 T).2.2.2.2.2.2.2.2
    (θ.hom.app a) (θ.hom.app b) W
    ((((overmapAt J f d T).obj a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (overmapOfAt J f d T (a) W (p)))
    ((((overmapAt J f d T).obj b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (overmapOfAt J f d T (b) W (q)))
  have hreda : overmapSecAt J f d T a W (overmapOfAt J f d T (a) W (p)) = p :=
    overmapSection_overmapOfSection J f d.left d.right d.hom T a W p
  have hredb : overmapSecAt J f d T b W (overmapOfAt J f d T (b) W (q)) = q :=
    overmapSection_overmapOfSection J f d.left d.right d.hom T b W q
  rw [h3, hθ a W, hθ b W, hreda, hredb]
  have hμcomp := CategoryTheory.Functor.LaxMonoidal.comp_μ (overmapBasePush J f sq T) (overmapAt J f e T) a b
  rw [hμcomp, app_comp]
  have h_fwd := quotientPicard_overmapBraidedSel_spec J f e.left e.right e.hom T Bfe hBfe
    ((overmapBasePush J f sq T).obj a) ((overmapBasePush J f sq T).obj b) W (((a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (q))
  have h_fwd' : (Functor.LaxMonoidal.μ (overmapAt J f e T) ((overmapBasePush J f sq T).obj a) ((overmapBasePush J f sq T).obj b)).toIso.hom.hom.hom.app
        (op W)
        (quotientPicardSection (J.over V) (((overmapPull J f).obj e.left)) (((overmapPull J f).obj e.right)) ((overmapPull J f).map e.hom) T (((overmapPushThen J f sq T)).obj a) (((overmapPushThen J f sq T)).obj b) W (overmapOfAt J f e T ((overmapBasePush J f sq T).obj a) W (((a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (p))) (overmapOfAt J f e T ((overmapBasePush J f sq T).obj b) W (((b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (q))))
      = overmapOfAt J f e T ((overmapBasePush J f sq T).obj a ⊗ (overmapBasePush J f sq T).obj b) W (quotientPicardSection (J.over U) e.left e.right e.hom (overmapBasePoint f T) ((overmapBasePush J f sq T).obj a) ((overmapBasePush J f sq T).obj b) ((overMapSliceForward f T).obj W) (((a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (q))) :=
    h_fwd
  rw [h_fwd']
  have hmap : ((overmapAt J f e T).map (Functor.LaxMonoidal.μ (overmapBasePush J f sq T) a b)).toIso.hom.hom.hom.app (op W)
        (overmapOfAt J f e T ((overmapBasePush J f sq T).obj a ⊗ (overmapBasePush J f sq T).obj b) W (quotientPicardSection (J.over U) e.left e.right e.hom (overmapBasePoint f T) ((overmapBasePush J f sq T).obj a) ((overmapBasePush J f sq T).obj b) ((overMapSliceForward f T).obj W) (((a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (q))))
      = overmapOfAt J f e T ((overmapBasePush J f sq T).obj (a ⊗ b)) W (((Functor.LaxMonoidal.μ (overmapBasePush J f sq T) a b).toIso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W)) (quotientPicardSection (J.over U) e.left e.right e.hom (overmapBasePoint f T) ((overmapBasePush J f sq T).obj a) ((overmapBasePush J f sq T).obj b) ((overMapSliceForward f T).obj W) (((a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (q))))) :=
    overmapFunctor_map_app J f e.left e.right e.hom T _ W _
  rw [hmap]
  have h_push' : ((Functor.LaxMonoidal.μ (overmapBasePush J f sq T) a b).toIso.hom.hom.hom.app (op ((overMapSliceForward f T).obj W)) (quotientPicardSection (J.over U) e.left e.right e.hom (overmapBasePoint f T) ((overmapBasePush J f sq T).obj a) ((overmapBasePush J f sq T).obj b) ((overMapSliceForward f T).obj W) (((a).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (p)) (((b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (q))))
      = ((a ⊗ b).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (quotientPicardSection (J.over U) d.left d.right d.hom (overmapBasePoint f T) (a) (b) ((overMapSliceForward f T).obj W) (p) (q)) := by
    obtain rfl := eq_of_heq hBpL'
    exact QuotientObject.pushforward_generator (J := J.over U) (overmapBasePoint f T)
      (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left)
      (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.right)
      ((((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map_commSq (CommSq.mk sq.w.symm)).w)
      a b ((overMapSliceForward f T).obj W) p q
  rw [h_push']

theorem thetaMonoidal_tensor_apply
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V)
    :
    letI : MonoidalCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
    letI : MonoidalCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
    letI : SymmetricCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
    letI : SymmetricCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
    letI : BraidedCategory (overmapSrcQuot J f d T) :=
      (inferInstance : SymmetricCategory (overmapSrcQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (overmapSrcQuot J f e T) :=
      (inferInstance : SymmetricCategory (overmapSrcQuot J f e T)).toBraidedCategory
    letI : BraidedCategory (overmapTgtQuot J f d T) :=
      (inferInstance : SymmetricCategory (overmapTgtQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (overmapTgtQuot J f e T) :=
      (inferInstance : SymmetricCategory (overmapTgtQuot J f e T)).toBraidedCategory
    ∀ (θ : (overmapThenPush J f sq T) ≅ (overmapPushThen J f sq T)),
      (∀ (x : overmapSrcQuot J f d T) (W : Over T)
        (q : ((overmapAt J f d T).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ.hom.app x).toIso.hom.hom.hom.app (op W) ((((overmapAt J f d T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (q))) =
          overmapOfAt J f e T ((overmapBasePush J f sq T).obj x) W (((x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (overmapSecAt J f d T x W q))) →
    ∀ (Bfd : (overmapAt J f d T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f d.left d.right d.hom T) Bfd →
    ∀ (BpU : (overmapSqPush J f sq T).Braided),
      HEq BpU (Classical.choose (QuotientObject.pushforward_local_additive
      (J := J.over V) (d := (overmapPull J f).map d.hom)
      (d' := (overmapPull J f).map e.hom) T
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((overmapPull J f).map sq.left)) 0
      (((J.over V).overPullback AddCommGrpCat.{w} T).map
        ((overmapPull J f).map sq.right)) 0
      ((((J.over V).overPullback AddCommGrpCat.{w} T).map_commSq
        ((overmapPull J f).map_commSq (CommSq.mk sq.w.symm))).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    ∀ (BpL : (overmapBasePush J f sq T).Braided),
      HEq BpL (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d.hom) (d' := e.hom) (overmapBasePoint f T)
      (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left) 0
      (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.right) 0
      ((((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map_commSq (CommSq.mk sq.w.symm)).w)
      ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1) →
    ∀ (Bfe : (overmapAt J f e T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f e.left e.right e.hom T) Bfe →
    letI : (overmapAt J f d T).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
    letI : (overmapSqPush J f sq T).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
    letI : (overmapBasePush J f sq T).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
    letI : (overmapAt J f e T).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
    ∀ a b : overmapSrcQuot J f d T,
      Functor.LaxMonoidal.μ (overmapThenPush J f sq T) a b ≫ θ.hom.app (a ⊗ b) =
        (θ.hom.app a ⊗ₘ θ.hom.app b) ≫ Functor.LaxMonoidal.μ (overmapPushThen J f sq T) a b := by
  letI : MonoidalCategory (overmapSrcQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) d).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory (overmapSrcQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over U) e).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory (overmapTgtQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
  letI : MonoidalCategory (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
  letI : SymmetricCategory (overmapSrcQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) d).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory (overmapSrcQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over U) e).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory (overmapTgtQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
  letI : SymmetricCategory (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
  letI : BraidedCategory (overmapSrcQuot J f d T) :=
    (inferInstance : SymmetricCategory (overmapSrcQuot J f d T)).toBraidedCategory
  letI : BraidedCategory (overmapSrcQuot J f e T) :=
    (inferInstance : SymmetricCategory (overmapSrcQuot J f e T)).toBraidedCategory
  letI : BraidedCategory (overmapTgtQuot J f d T) :=
    (inferInstance : SymmetricCategory (overmapTgtQuot J f d T)).toBraidedCategory
  letI : BraidedCategory (overmapTgtQuot J f e T) :=
    (inferInstance : SymmetricCategory (overmapTgtQuot J f e T)).toBraidedCategory
  intro θ hθ Bfd hBfd BpU hBpU BpL hBpL Bfe hBfe
  letI : (overmapAt J f d T).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
  letI : (overmapSqPush J f sq T).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
  letI : (overmapBasePush J f sq T).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
  letI : (overmapAt J f e T).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
  intro a b
  apply thetaMonoidal_local_ext J f sq T a b
  intro W s t
  exact thetaMonoidal_pointwise J f sq T θ hθ Bfd hBfd BpU hBpU BpL hBpL Bfe hBfe a b W s t

theorem thetaMonoidal_tensor
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V)
    {F : QuotientObject.MonoidalStackMorphism (J.over U) d.left d.right e.left e.right d.hom e.hom
      (fun Y => quotientPicardMonoidal (J.over U) d ⟨op Y⟩)
      (fun Y => quotientPicardMonoidal (J.over U) e ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over U) d ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over U) e ⟨op Y⟩)}
    {FU : QuotientObject.MonoidalStackMorphism (J.over V)
      (((overmapPull J f).mapArrow.obj d).left)
      (((overmapPull J f).mapArrow.obj d).right)
      (((overmapPull J f).mapArrow.obj e).left)
      (((overmapPull J f).mapArrow.obj e).right)
      (((overmapPull J f).mapArrow.obj d).hom)
      (((overmapPull J f).mapArrow.obj e).hom)
      (fun Y => quotientPicardMonoidal (J.over V)
        ((overmapPull J f).mapArrow.obj d) ⟨op Y⟩)
      (fun Y => quotientPicardMonoidal (J.over V)
        ((overmapPull J f).mapArrow.obj e) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over V)
        ((overmapPull J f).mapArrow.obj d) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over V)
        ((overmapPull J f).mapArrow.obj e) ⟨op Y⟩)}
    (hFcomp : QuotientObject.MonoidalStackMorphism.fiberCompatible d.hom e.hom F)
    (hFUcomp : QuotientObject.MonoidalStackMorphism.fiberCompatible
      (((overmapPull J f).mapArrow.obj d).hom)
      (((overmapPull J f).mapArrow.obj e).hom) FU) :
    letI : MonoidalCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
    letI : MonoidalCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
    letI : SymmetricCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
    letI : SymmetricCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
    letI : BraidedCategory (overmapSrcQuot J f d T) :=
      (inferInstance : SymmetricCategory (overmapSrcQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (overmapSrcQuot J f e T) :=
      (inferInstance : SymmetricCategory (overmapSrcQuot J f e T)).toBraidedCategory
    letI : BraidedCategory (overmapTgtQuot J f d T) :=
      (inferInstance : SymmetricCategory (overmapTgtQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (overmapTgtQuot J f e T) :=
      (inferInstance : SymmetricCategory (overmapTgtQuot J f e T)).toBraidedCategory
    ∀ (θ : (overmapThenPush J f sq T) ≅ (overmapPushThen J f sq T)),
      (∀ (x : overmapSrcQuot J f d T) (W : Over T)
        (q : ((overmapAt J f d T).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ.hom.app x).toIso.hom.hom.hom.app (op W) ((((overmapAt J f d T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (q))) =
          overmapOfAt J f e T ((overmapBasePush J f sq T).obj x) W (((x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (overmapSecAt J f d T x W q))) →
    ∀ (Bfd : (overmapAt J f d T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f d.left d.right d.hom T) Bfd →
    ∀ (BpU : (overmapSqPush J f sq T).Braided),
      HEq BpU (FU.fiber ((overmapPull J f).mapArrow.map sq).left
        ((overmapPull J f).mapArrow.map sq).right
        ((overmapPull J f).mapArrow.map sq).w.symm T) →
    ∀ (BpL : (overmapBasePush J f sq T).Braided),
      HEq BpL (F.fiber sq.left sq.right sq.w.symm (overmapBasePoint f T)) →
    ∀ (Bfe : (overmapAt J f e T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f e.left e.right e.hom T) Bfe →
    letI : (overmapAt J f d T).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
    letI : (overmapSqPush J f sq T).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
    letI : (overmapBasePush J f sq T).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
    letI : (overmapAt J f e T).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
    ∀ a b : overmapSrcQuot J f d T,
      Functor.LaxMonoidal.μ (overmapThenPush J f sq T) a b ≫ θ.hom.app (a ⊗ b) =
        (θ.hom.app a ⊗ₘ θ.hom.app b) ≫ Functor.LaxMonoidal.μ (overmapPushThen J f sq T) a b := by
  intro θ hθ Bfd hBfd BpU hBpU BpL hBpL Bfe hBfe
  have hBpU' := hBpU.trans (hFUcomp.2.1
    ((overmapPull J f).mapArrow.map sq).left
    ((overmapPull J f).mapArrow.map sq).right
    ((overmapPull J f).mapArrow.map sq).w.symm T)
  have hBpL' := hBpL.trans (hFcomp.2.1 sq.left sq.right sq.w.symm (overmapBasePoint f T))
  intro a b
  exact thetaMonoidal_tensor_apply J f sq T θ hθ Bfd hBfd BpU hBpU' BpL hBpL' Bfe hBfe a b

/-- At a single `T` over `V`, with base point `overmapBasePoint f T` over `U`
obtained by postcomposing `T.hom` with `f`, for arrows `d` and `e` in
`Sheaf (J.over U) AddCommGrpCat.{w}` and `sq : d ⟶ e`: given monoidal stack
morphisms `F` over `J.over U` for `sq` and `FU` over `J.over V` for the pulled
`sq`, both fibre-compatible (`hFcomp`, `hFUcomp`), any fibre comparison `θ`
from forward-then-push (`overmapThenPush J f sq T`) to push-then-forward
(`overmapPushThen J f sq T`) satisfying the generator equation has a monoidal
inverse `NatTrans.IsMonoidal θ.inv`, for the braided structures `Bfd` and
`Bfe` heterogeneously equal to the selected `quotientPicard_overmapBraidedSel`
for `d` and `e` at `T`, `BpU` heterogeneously equal to the `FU.fiber` of the
pulled square at `T`, and `BpL` heterogeneously equal to the `F.fiber` of
`sq` at the base point. -/
public theorem quotientPicard_overmapPushforward_thetaMonoidal
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (sq : d ⟶ e) (T : Over V)
    {F : QuotientObject.MonoidalStackMorphism (J.over U) d.left d.right e.left e.right d.hom e.hom
      (fun Y => quotientPicardMonoidal (J.over U) d ⟨op Y⟩)
      (fun Y => quotientPicardMonoidal (J.over U) e ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over U) d ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over U) e ⟨op Y⟩)}
    {FU : QuotientObject.MonoidalStackMorphism (J.over V)
      (((overmapPull J f).mapArrow.obj d).left)
      (((overmapPull J f).mapArrow.obj d).right)
      (((overmapPull J f).mapArrow.obj e).left)
      (((overmapPull J f).mapArrow.obj e).right)
      (((overmapPull J f).mapArrow.obj d).hom)
      (((overmapPull J f).mapArrow.obj e).hom)
      (fun Y => quotientPicardMonoidal (J.over V)
        ((overmapPull J f).mapArrow.obj d) ⟨op Y⟩)
      (fun Y => quotientPicardMonoidal (J.over V)
        ((overmapPull J f).mapArrow.obj e) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over V)
        ((overmapPull J f).mapArrow.obj d) ⟨op Y⟩)
      (fun Y => quotientPicardSymmetric (J.over V)
        ((overmapPull J f).mapArrow.obj e) ⟨op Y⟩)}
    (hFcomp : QuotientObject.MonoidalStackMorphism.fiberCompatible d.hom e.hom F)
    (hFUcomp : QuotientObject.MonoidalStackMorphism.fiberCompatible
      (((overmapPull J f).mapArrow.obj d).hom)
      (((overmapPull J f).mapArrow.obj e).hom) FU) :
    letI : MonoidalCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : MonoidalCategory (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
    letI : MonoidalCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
    letI : SymmetricCategory (overmapSrcQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over U) d).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (overmapSrcQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over U) e).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
    letI : SymmetricCategory (overmapTgtQuot J f d T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
    letI : SymmetricCategory (overmapTgtQuot J f e T) :=
      (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
    letI : BraidedCategory (overmapSrcQuot J f d T) :=
      (inferInstance : SymmetricCategory (overmapSrcQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (overmapSrcQuot J f e T) :=
      (inferInstance : SymmetricCategory (overmapSrcQuot J f e T)).toBraidedCategory
    letI : BraidedCategory (overmapTgtQuot J f d T) :=
      (inferInstance : SymmetricCategory (overmapTgtQuot J f d T)).toBraidedCategory
    letI : BraidedCategory (overmapTgtQuot J f e T) :=
      (inferInstance : SymmetricCategory (overmapTgtQuot J f e T)).toBraidedCategory
    ∀ (θ : ((overmapThenPush J f sq T)) ≅ ((overmapPushThen J f sq T))),
      (∀ (x : overmapSrcQuot J f d T) (W : Over T)
        (q : ((overmapAt J f d T).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ.hom.app x).toIso.hom.hom.hom.app (op W) ((((overmapAt J f d T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((overmapPull J f).map sq.left)))).hom.app (op W) (q))) =
          overmapOfAt J f e T ((overmapBasePush J f sq T).obj x) W (((x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over (overmapBasePoint f T))).map (((J.over U).overPullback AddCommGrpCat.{w} (overmapBasePoint f T)).map sq.left))).hom.app (op ((overMapSliceForward f T).obj W)) (overmapSecAt J f d T x W q))) →
    ∀ (Bfd : (overmapAt J f d T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f d.left d.right d.hom T) Bfd →
    ∀ (BpU : (overmapSqPush J f sq T).Braided),
      HEq BpU (FU.fiber ((overmapPull J f).mapArrow.map sq).left
        ((overmapPull J f).mapArrow.map sq).right
        ((overmapPull J f).mapArrow.map sq).w.symm T) →
    ∀ (BpL : (overmapBasePush J f sq T).Braided),
      HEq BpL (F.fiber sq.left sq.right sq.w.symm (overmapBasePoint f T)) →
    ∀ (Bfe : (overmapAt J f e T).Braided),
      HEq (quotientPicard_overmapBraidedSel J f e.left e.right e.hom T) Bfe →
    letI : (overmapAt J f d T).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
    letI : (overmapSqPush J f sq T).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
    letI : (overmapBasePush J f sq T).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
    letI : (overmapAt J f e T).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
    NatTrans.IsMonoidal θ.inv := by
  intro θ hθ Bfd hBfd BpU hBpU BpL hBpL Bfe hBfe
  letI : MonoidalCategory (overmapSrcQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) d).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory (overmapSrcQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over U) e).monoidal ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : MonoidalCategory (overmapTgtQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).monoidal ⟨op T⟩
  letI : MonoidalCategory (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).monoidal ⟨op T⟩
  letI : SymmetricCategory (overmapSrcQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over U) d).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory (overmapSrcQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over U) e).symmetric ((Over.map f).op.toPseudofunctor.obj ⟨op T⟩)
  letI : SymmetricCategory (overmapTgtQuot J f d T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj d)).symmetric ⟨op T⟩
  letI : SymmetricCategory (overmapTgtQuot J f e T) :=
    (PicardStackDiagram.ofArrow (J.over V) ((overmapPull J f).mapArrow.obj e)).symmetric ⟨op T⟩
  letI : BraidedCategory (overmapSrcQuot J f d T) :=
    (inferInstance : SymmetricCategory (overmapSrcQuot J f d T)).toBraidedCategory
  letI : BraidedCategory (overmapSrcQuot J f e T) :=
    (inferInstance : SymmetricCategory (overmapSrcQuot J f e T)).toBraidedCategory
  letI : BraidedCategory (overmapTgtQuot J f d T) :=
    (inferInstance : SymmetricCategory (overmapTgtQuot J f d T)).toBraidedCategory
  letI : BraidedCategory (overmapTgtQuot J f e T) :=
    (inferInstance : SymmetricCategory (overmapTgtQuot J f e T)).toBraidedCategory
  -- the selected structures, as named by the landed generator formulas
  letI : (overmapAt J f d T).LaxMonoidal := Bfd.toMonoidal.toLaxMonoidal
  letI : (overmapSqPush J f sq T).LaxMonoidal := BpU.toMonoidal.toLaxMonoidal
  letI : (overmapBasePush J f sq T).LaxMonoidal := BpL.toMonoidal.toLaxMonoidal
  letI : (overmapAt J f e T).LaxMonoidal := Bfe.toMonoidal.toLaxMonoidal
  haveI : NatTrans.IsMonoidal θ.hom := by
    letI : (overmapBasePush J f sq T).Monoidal := BpL.toMonoidal
    letI : (overmapAt J f e T).Monoidal := Bfe.toMonoidal
    exact Stacks.CategoryTheory.NatTrans.isMonoidal_of_tensor θ.hom
      (thetaMonoidal_tensor J f sq T hFcomp hFUcomp θ hθ Bfd hBfd BpU hBpU BpL hBpL Bfe hBfe)
  infer_instance

end HodgeAtoms.Stack
