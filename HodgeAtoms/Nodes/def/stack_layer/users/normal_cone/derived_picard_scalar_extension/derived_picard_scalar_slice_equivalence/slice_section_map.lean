module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_section_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.section_map_along

/-!
# Restriction of maps of sections to a slice

A morphism of presented scalar diagrams with a map on sections restricts to a morphism of the
restricted diagrams, whose map on sections is the transport of the given one.
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

/-- Transport to the iterated slice carries maps of sections along a map of arrows to maps along
the corresponding map of the arrows with values in which the transports are taken. -/
theorem IsSectionMapAlong.slice {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {U : C}
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} {sq : d ⟶ e}
    {Y Z : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {i : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ⟶ Y}
    {i' : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e ⟶ Z} {τ : Y ⟶ Z}
    (hτ : i ≫ τ = (J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq ≫ i')
    {T : Pseudofunctor.StrongTrans
      ((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom))
      (abelianQuotientStack (J.over U) Y.left Y.right Y.hom)}
    {T' : Pseudofunctor.StrongTrans
      ((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J e.left e.right e.hom))
      (abelianQuotientStack (J.over U) Z.left Z.right Z.hom)}
    (S : SliceSections J U d i T) (S' : SliceSections J U e i' T') {V : Over U}
    {x : sliceQuotientObjects J d.left d.right d.hom V.left}
    {y : sliceQuotientObjects J e.left e.right e.hom V.left}
    {t : ∀ W : Over V.left, x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W)}
    (ht : IsSectionMapAlong sq x y t)
    {t' : ∀ W : Over V, ((show sliceQuotientObjects J d.left d.right d.hom V.left ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V from
        (T.app ⟨op V⟩).toFunctor).obj x).torsor.sheaf.obj.obj (op W) →
      ((show sliceQuotientObjects J e.left e.right e.hom V.left ⥤
        sliceQuotientObjects (J.over U) Z.left Z.right Z.hom V from
        (T'.app ⟨op V⟩).toFunctor).obj y).torsor.sheaf.obj.obj (op W)}
    (h : ∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
      t' W (S.sec V x W p) = S'.sec V y W (t (V.iteratedSliceForward.obj W) p)) :
    IsSectionMapAlong (J := J.over U) τ
      ((show sliceQuotientObjects J d.left d.right d.hom V.left ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V from
        (T.app ⟨op V⟩).toFunctor).obj x)
      ((show sliceQuotientObjects J e.left e.right e.hom V.left ⥤
        sliceQuotientObjects (J.over U) Z.left Z.right Z.hom V from
        (T'.app ⟨op V⟩).toFunctor).obj y) t' where
  res {W W'} g q := by
    obtain ⟨p, rfl⟩ := (S.sec_bijective V x W).2 q
    refine (congrArg _ (h W p)).trans ((S'.sec_res V y g _).trans ?_)
    exact Eq.trans (congrArg _ (ht.res (V.iteratedSliceForward.map g) p))
      ((congrArg (t' W') (S.sec_res V x g p)).trans (h W' _)).symm
  smul W a q := by
    obtain ⟨p, rfl⟩ := (S.sec_bijective V x W).2 q
    obtain ⟨a, rfl⟩ := S.left_surjective V W a
    refine (congrArg (t' W) (S.sec_smul V x W a p).symm).trans ((h W _).trans ?_)
    refine Eq.trans (congrArg _ (ht.smul (V.iteratedSliceForward.obj W) a p)) ?_
    refine (S'.sec_smul V y W _ _).trans (congrArg₂ (fun b r => abelianSheafToGrpSheafObjEquiv
      (Z.left.over V) (op W) (Multiplicative.ofAdd b) • r) ?_ (h W p).symm)
    exact (congrArg (fun f => (((J.over U).overPullback AddCommGrpCat.{w} V).map f).hom.app (op W) a)
      (congrArg CommaMorphism.left hτ)).symm
  toB W q := by
    obtain ⟨p, rfl⟩ := (S.sec_bijective V x W).2 q
    refine (congrArg _ (h W p)).trans ((S'.sec_toB V y W _).trans ?_)
    refine (congrArg _ (ht.toB (V.iteratedSliceForward.obj W) p)).trans ?_
    refine Eq.trans ?_ (congrArg _ (S.sec_toB V x W p).symm)
    exact (congrArg (fun f : ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right ⟶ Z.right =>
      (((J.over U).overPullback AddCommGrpCat.{w} V).map f).hom.app (op W)
        (show (((J.over U).overPullback AddCommGrpCat.{w} V).obj
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d).right).obj.obj (op W) from
            x.toB (V.iteratedSliceForward.obj W) p)) (congrArg CommaMorphism.right hτ)).symm

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {U : C}
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

set_option quotPrecheck false in
local notation "pur[" O "]" => (multiplicativeScalarRestrictionSection (O).obj).toFunctor
set_option quotPrecheck false in
local notation "PresentedBy[" J ", " O ", " H ", " h ", " d "]" =>
  ((H).reindex (multiplicativeScalarRestrictionSection (O).obj).toFunctor).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
    (PicardStackDiagram.reindexTransition
      (multiplicativeScalarRestrictionSection (O).obj).toFunctor h)
    (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d))
set_option quotPrecheck false in
local notation "ScalarIsos[" O ", " H ", " η ", " d "]" =>
  ∀ (U : _) (s : (O).obj.obj (op U)),
    ((H).diagram.map ((Grothendieck.ι (scalarMonoids (O).obj) (op U)).map
      (show (SingleObj.star ((O).obj.obj (op U))) ⟶ SingleObj.star ((O).obj.obj (op U)) from
        s)).toLoc).toFunctor ⋙ ((η).toStrongTrans.app ⟨op U⟩).toFunctor ≅
      ((η).toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar (d).hom U s
set_option quotPrecheck false in
local notation "kₛ[" O ", " U "]" => Grothendieck.pre (scalarMonoids (O).obj) (Over.forget U).op
set_option quotPrecheck false in
local notation "SliceTransport[" J ", " O ", " U ", " d "]" =>
  ((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).reindex
      (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (GrothendieckTopology.over J U)
      ((SheafOfModules.toSheaf (Sheaf.over O U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d)))
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (GrothendieckTopology.over J U) _)

variable {d e : Arrow (SheafOfModules.{w} O)}
  {H K : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
  {k : K.Transition} {η : PresentedBy[J, O, H, h, d]} {κ : PresentedBy[J, O, K, k, e]}
  {ηcan : SliceTransport[J, O, U, d]} {κcan : SliceTransport[J, O, U, e]}
  {σ : ScalarIsos[O, H, η, d]} {σ' : ScalarIsos[O, K, κ, e]}

/-- The restriction to `C/U` of a morphism of presented diagrams with a map on sections: the image
of the transport of a section is the transport of its image. -/
@[blueprint "slice_scalar_section_map"]
theorem exists_slice_sectionMap (D : SlicePresentationData U η ηcan σ)
    (D' : SlicePresentationData U κ κcan σ') (hσ : ScalarPresentationLaws d H h η σ)
    (hσ' : ScalarPresentationLaws e K k κ σ') {a : H.Hom K h k}
    (q : ScalarSectionMap (presentationGenerators d H h η σ hσ)
      (presentationGenerators e K k κ σ' hσ') a) :
    ∃ r : ScalarSectionMap
        (presentationGenerators (J := J.over U) (O := O.over U)
          ((SheafOfModules.overFunctor O U).mapArrow.obj d) (H.reindex kₛ[O, U])
          (PicardStackDiagram.reindexTransition kₛ[O, U] h) (slicePresentation U η ηcan) D.iso
          (D.laws hσ))
        (presentationGenerators (J := J.over U) (O := O.over U)
          ((SheafOfModules.overFunctor O U).mapArrow.obj e) (K.reindex kₛ[O, U])
          (PicardStackDiagram.reindexTransition kₛ[O, U] k) (slicePresentation U κ κcan) D'.iso
          (D'.laws hσ'))
        (a.reindex kₛ[O, U]),
      ∀ (V : Over U) (x : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩) (W : Over V)
        (p : (presentationGenerators d H h η σ hσ).sec (op V.left)
          (V.iteratedSliceForward.obj W) x),
        r.val (b := op V) (j := W) x (D.sec V x W p) =
          D'.sec V ((a.toStrongTrans.app ⟨(pur[O]).obj (op V.left)⟩).toFunctor.obj x) W
            (q.val (b := op V.left) (j := V.iteratedSliceForward.obj W) x p) := by
  let v (V : Over U) (W : Over V) (x : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩)
      (r : (((slicePresentation U η ηcan).toStrongTrans.app ⟨op V⟩).toFunctor.obj
        x).torsor.sheaf.obj.obj (op W)) :=
    D'.sec V ((a.toStrongTrans.app ⟨(pur[O]).obj (op V.left)⟩).toFunctor.obj x) W
      (q.val (b := op V.left) (j := V.iteratedSliceForward.obj W) x
        (Function.surjInv (D.sec_bijective V x W).2 r))
  have hv : ∀ (V : Over U) (W : Over V) (x : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩)
      (p : (presentationGenerators d H h η σ hσ).sec (op V.left)
          (V.iteratedSliceForward.obj W) x),
      v V W x (D.sec V x W p) =
        D'.sec V ((a.toStrongTrans.app ⟨(pur[O]).obj (op V.left)⟩).toFunctor.obj x) W
          (q.val (b := op V.left) (j := V.iteratedSliceForward.obj W) x p) := fun V W x p =>
    congrArg (fun p' => D'.sec V ((a.toStrongTrans.app ⟨(pur[O]).obj (op V.left)⟩).toFunctor.obj x) W
      (q.val (b := op V.left) (j := V.iteratedSliceForward.obj W) x p'))
      ((D.sec_bijective V x W).1 (Function.surjInv_eq (D.sec_bijective V x W).2 _))
  refine ⟨{ val := fun {b W} x r => v b.unop W x r
            map_val := fun {b W x y} f r => ?_
            res_val := fun {b c} g {W} x r => ?_
            ten_val := fun {b W} x y r r' => ?_
            gen_val := fun b s {W} x r => ?_ }, fun V x W p => hv V W x p⟩
  · obtain ⟨p, rfl⟩ := (D.sec_bijective b.unop x W).2 r
    refine (congrArg _ (hv b.unop W x p)).trans ((D'.map_sec b.unop _ W _).trans ?_)
    refine Eq.trans (congrArg _ (q.map_val (b := op b.unop.left) f p)) ?_
    exact ((congrArg (v b.unop W y) (D.map_sec b.unop f W p)).trans (hv b.unop W y _)).symm
  · obtain ⟨p, rfl⟩ := (D.sec_bijective b.unop x ((Over.map g.unop).obj W)).2 r
    refine (congrArg _ ((congrArg (v c.unop W _) (D.res_sec g.unop x W p)).trans
      (hv c.unop W _ _))).trans ((D'.map_sec c.unop _ W _).trans ?_)
    refine Eq.trans (congrArg _ (q.res_val (b := op b.unop.left) (c := op c.unop.left)
      g.unop.left.op (j := c.unop.iteratedSliceForward.obj W) x p)) ?_
    exact ((congrArg _ (hv b.unop _ x p)).trans (D'.res_sec g.unop _ W _)).symm
  · obtain ⟨p, rfl⟩ := (D.sec_bijective b.unop x W).2 r
    obtain ⟨p', rfl⟩ := (D.sec_bijective b.unop y W).2 r'
    refine (congrArg _ ((congrArg₂ (fun u u' => (presentationGenerators (J := J.over U)
      (O := O.over U) ((SheafOfModules.overFunctor O U).mapArrow.obj e) (K.reindex kₛ[O, U])
      (PicardStackDiagram.reindexTransition kₛ[O, U] k) (slicePresentation U κ κcan) D'.iso
      (D'.laws hσ')).ten u u') (hv b.unop W x p) (hv b.unop W y p')).trans
        (D'.ten_sec b.unop _ _ W _ _))).trans ((D'.map_sec b.unop _ W _).trans ?_)
    refine Eq.trans (congrArg _ (q.ten_val (b := op b.unop.left) x y p p')) ?_
    exact ((congrArg (v b.unop W _) (D.ten_sec b.unop x y W p p')).trans
      (hv b.unop W _ _)).symm
  · obtain ⟨p, rfl⟩ := (D.sec_bijective b.unop x W).2 r
    refine (congrArg _ ((congrArg (v b.unop W _) (D.gen b.unop s x W p)).trans
      (hv b.unop W _ _))).trans ((D'.map_sec b.unop _ W _).trans ?_)
    refine Eq.trans (congrArg _ (q.gen_val (op b.unop.left) s x p)) ?_
    exact ((congrArg _ (hv b.unop W x p)).trans (D'.gen b.unop s _ W _)).symm

end HodgeAtoms.Stack
