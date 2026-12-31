module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.presentation_laws_mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_pure_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.reindex_constraints
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_cells
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Restriction of a scalar presentation to a slice

A scalar diagram presented by the quotient of a map of modules restricts to a scalar diagram over
`C/U`, presented by the quotient of the restricted map: the presentation is the restricted one
followed by a braided slice transport, and the scalar comparison isomorphisms are those of the
diagram followed by the transport of scalar endofunctors.
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} (U : C)
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

set_option quotPrecheck false in
local notation "pur[" O "]" => (multiplicativeScalarRestrictionSection (O).obj).toFunctor
set_option quotPrecheck false in
local notation "kₛ[" O ", " U "]" => Grothendieck.pre (scalarMonoids (O).obj) (Over.forget U).op
set_option quotPrecheck false in
local notation "arr[" O ", " d "]" => (SheafOfModules.toSheaf O).mapArrow.obj d
set_option quotPrecheck false in
local notation "scal[" O ", " b ", " s "]" =>
  (show (multiplicativeScalarRestrictionSection (O).obj).toFunctor.obj b ⟶
      (multiplicativeScalarRestrictionSection (O).obj).toFunctor.obj b from
    (Grothendieck.ι (scalarMonoids (O).obj) b).map
      (show SingleObj.star ((O).obj.obj b) ⟶ SingleObj.star ((O).obj.obj b) from s))

variable {d : Arrow (SheafOfModules.{w} O)}
    {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))}
    {h : H.Transition}
    (η : (H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
      (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d)))
    (ηcan : ((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).reindex
        (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) ((SheafOfModules.toSheaf (O.over U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d)))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
      (quotientPicardRestriction (J.over U) _))

section

-- Compare the chosen Picard structures by their arrows, never by their existence proofs.
set_option allowUnsafeReducibility true in
attribute [local irreducible] quotientPicardMonoidal quotientPicardSymmetric

/-- The restriction of a scalar presentation to `C/U`: the comparison of the two restrictions of the
scalar diagram, then the restricted presentation followed by a slice transport. -/
@[blueprint "slice_scalar_presentation"]
noncomputable abbrev slicePresentation :
    ((H.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).reindex
        (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).Hom
      (PicardStackDiagram.ofArrow (J.over U) ((SheafOfModules.toSheaf (O.over U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d)))
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor
        (PicardStackDiagram.reindexTransition
          (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op) h))
      (quotientPicardRestriction (J.over U) ((SheafOfModules.toSheaf (O.over U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d))) :=
  (slicePureComparison O U H h).comp ((η.reindex (Over.forget U).op).comp ηcan)

end

private theorem id_comp_comp_μ {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D] (F : A ⥤ B) (G : B ⥤ D)
    [F.LaxMonoidal] [G.LaxMonoidal] (x y : A) :
    Functor.LaxMonoidal.μ (𝟭 A ⋙ F ⋙ G) x y =
      Functor.LaxMonoidal.μ G (F.obj x) (F.obj y) ≫ G.map (Functor.LaxMonoidal.μ F x y) := by
  simp [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ]

private theorem comp_map_of_eq_id {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {X : B}
    {y : A} (g : X ⟶ F.obj y) (i : y ⟶ y) (h : i = 𝟙 y) : g ≫ F.map i = g := by
  rw [h, CategoryTheory.Functor.map_id, Category.comp_id]

variable {η ηcan}

section Data

variable (η ηcan) (σ : ∀ (U : C) (s : O.obj.obj (op U)),
      (H.diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from
          s)).toLoc).toFunctor ⋙ (η.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (η.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar d.hom U s)

/-- Scalar comparison isomorphisms of a restricted presentation: the slice transport carries
sections, compatibly with contracted sections and with scalars, and the generators of the restricted
presentation are the transports of the generators of the presentation. -/
@[blueprint "slice_scalar_presentation_data"]
structure SlicePresentationData where
  /-- The slice transport and its action on sections. -/
  transport : SliceTransportData (d := d)
    (Y := (SheafOfModules.toSheaf (O.over U)).mapArrow.obj
      ((SheafOfModules.overFunctor O U).mapArrow.obj d))
    (fun V s => moduleScalar (J := J.over U) (O := O.over U)
      ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s)
    (fun V s x W p => moduleScalarGen (J := J.over U) (O := O.over U)
      ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s x W p) ηcan
  /-- The scalar comparison isomorphisms. -/
  iso (V : Over U) (s : (O.over U).obj.obj (op V)) :
    ((H.reindex kₛ[O, U]).diagram.map ((Grothendieck.ι (scalarMonoids (O.over U).obj) (op V)).map
      (show (SingleObj.star ((O.over U).obj.obj (op V))) ⟶
        SingleObj.star ((O.over U).obj.obj (op V)) from s)).toLoc).toFunctor ⋙
        ((slicePresentation U η ηcan).toStrongTrans.app ⟨op V⟩).toFunctor ≅
      ((slicePresentation U η ηcan).toStrongTrans.app ⟨op V⟩).toFunctor ⋙
        moduleScalar (J := J.over U) (O := O.over U)
          ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s
  gen (V : Over U) (s : O.obj.obj (op V.left)) (x : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩)
    (W : Over V) (p : ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x).torsor.sheaf.obj.obj
      (op (V.iteratedSliceForward.obj W))) :
    sliceQuotientSectionMap (J := J.over U) ((iso V s).inv.app x) W
      (moduleScalarGen (J := J.over U) (O := O.over U)
        ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s
        (((slicePresentation U η ηcan).toStrongTrans.app ⟨op V⟩).toFunctor.obj x) W
        (transport.sections.sec V ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x) W p)) =
    transport.sections.sec V ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj
        ((H.diagram.map (scal[O, op V.left, s]).toLoc).toFunctor.obj x)) W
      (sliceQuotientSectionMap ((σ V.left s).inv.app x) (V.iteratedSliceForward.obj W)
        (moduleScalarGen d.hom V.left s ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x)
          (V.iteratedSliceForward.obj W) p))

/-- A presentation followed by a slice transport has scalar comparison isomorphisms. -/
@[blueprint "slice_scalar_presentation_data_exists"]
theorem nonempty_slicePresentationData
    (T : SliceTransportData (d := d)
      (Y := (SheafOfModules.toSheaf (O.over U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d))
      (fun V s => moduleScalar (J := J.over U) (O := O.over U)
        ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s)
      (fun V s x W p => moduleScalarGen (J := J.over U) (O := O.over U)
        ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s x W p) ηcan) :
    Nonempty (SlicePresentationData U η ηcan σ) := by
  refine ⟨⟨T, fun V s => Functor.isoWhiskerRight (σ V.left s)
    (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor ≪≫
      Functor.isoWhiskerLeft (η.toStrongTrans.app ⟨op V.left⟩).toFunctor (T.scalarIso V s),
    fun V s x W p => ?_⟩⟩
  have h₁ := T.gen V s ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x) W p
  exact (congrArg (sliceQuotientSectionMap (J := J.over U)
    ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.map ((σ V.left s).inv.app x)) W) h₁).trans
    (T.sections.sec_map V ((σ V.left s).inv.app x) W _)

/-- The slice transport with values in the quotient diagram of the restricted map of modules. -/
@[blueprint "module_slice_transport_exists"]
theorem exists_moduleSliceTransport (d : Arrow (SheafOfModules.{w} O)) :
    ∃ ηcan : ((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).reindex
        (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) ((SheafOfModules.toSheaf (O.over U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d)))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
      (quotientPicardRestriction (J.over U) _),
      Nonempty (SliceTransportData (d := d)
        (Y := (SheafOfModules.toSheaf (O.over U)).mapArrow.obj
          ((SheafOfModules.overFunctor O U).mapArrow.obj d))
        (fun V s => moduleScalar (J := J.over U) (O := O.over U)
          ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s)
        (fun V s x W p => moduleScalarGen (J := J.over U) (O := O.over U)
          ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s x W p) ηcan) :=
  exists_sliceTransportData (d := d) (Y := (SheafOfModules.toSheaf (O.over U)).mapArrow.obj
      ((SheafOfModules.overFunctor O U).mapArrow.obj d)) U rfl
    (fun V s => moduleScalar (J := J.over U) (O := O.over U)
      ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s)
    HEq.rfl
    (fun V s x W p => moduleScalarGen (J := J.over U) (O := O.over U)
      ((SheafOfModules.overFunctor O U).mapArrow.obj d).hom V s x W p)
    HEq.rfl

end Data

namespace SlicePresentationData

variable {U} {σ : ∀ (U : C) (s : O.obj.obj (op U)),
      (H.diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from
          s)).toLoc).toFunctor ⋙ (η.toStrongTrans.app ⟨op U⟩).toFunctor ≅
        (η.toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar d.hom U s}
  (D : SlicePresentationData U η ηcan σ) (hσ : ScalarPresentationLaws d H h η σ)

/-- The transport of a section of an object of the presented diagram. -/
abbrev sec (V : Over U) (x : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩) (W : Over V)
    (p : ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x).torsor.sheaf.obj.obj
      (op (V.iteratedSliceForward.obj W))) :
    (((slicePresentation U η ηcan).toStrongTrans.app ⟨op V⟩).toFunctor.obj
      x).torsor.sheaf.obj.obj (op W) :=
  D.transport.sections.sec V ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x) W p

theorem sec_bijective (V : Over U) (x : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩) (W : Over V) :
    Function.Bijective (D.sec V x W) :=
  D.transport.sections.sec_bijective V ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x) W

/-- The restricted presentation acts on transported sections through the presentation. -/
theorem map_sec (V : Over U) {x y : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩} (f : x ⟶ y)
    (W : Over V) (p : ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x).torsor.sheaf.obj.obj
      (op (V.iteratedSliceForward.obj W))) :
    sliceQuotientSectionMap (J := J.over U)
      (((slicePresentation U η ηcan).toStrongTrans.app ⟨op V⟩).toFunctor.map f) W
      (D.sec V x W p) =
    D.sec V y W (sliceQuotientSectionMap ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.map f)
      (V.iteratedSliceForward.obj W) p) :=
  D.transport.sections.sec_map V ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.map f) W p

/-- Restriction of transported sections. -/
theorem res_sec {V V' : Over U} (f : V' ⟶ V) (x : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩)
    (W : Over V') (p : ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x).torsor.sheaf.obj.obj
      (op (V.iteratedSliceForward.obj ((Over.map f).obj W)))) :
    sliceQuotientSectionMap (J := J.over U)
      (((slicePresentation U η ηcan).toStrongTrans.naturality f.op.toLoc).inv.toNatTrans.app x) W
      (D.sec V x ((Over.map f).obj W) p) =
    D.sec V' ((H.diagram.map ((pur[O]).map f.left.op).toLoc).toFunctor.obj x) W
      (sliceQuotientSectionMap
        ((η.toStrongTrans.naturality f.left.op.toLoc).inv.toNatTrans.app x)
        (V'.iteratedSliceForward.obj W) p) := by
  have h₀ := (CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_inv_app
    (slicePureTransformation O U H)
    ((η.reindex (Over.forget U).op).comp ηcan).toStrongTrans f.op.toLoc x).trans
    ((comp_map_of_eq_id
      (((η.reindex (Over.forget U).op).comp ηcan).toStrongTrans.app ⟨op V'⟩).toFunctor
      ((((η.reindex (Over.forget U).op).comp ηcan).toStrongTrans.naturality
        f.op.toLoc).inv.toNatTrans.app x) _ (slicePureTransformation_naturality_inv_app O U H f.op.toLoc x)).trans
      (CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_inv_app
        (η.reindex (Over.forget U).op).toStrongTrans ηcan.toStrongTrans f.op.toLoc x))
  refine (congrArg (fun t => sliceQuotientSectionMap (J := J.over U) t W
    (D.sec V x ((Over.map f).obj W) p)) h₀).trans ?_
  refine (congrArg (sliceQuotientSectionMap (J := J.over U)
    ((ηcan.toStrongTrans.app ⟨op V'⟩).toFunctor.map
      ((η.toStrongTrans.naturality f.left.op.toLoc).inv.toNatTrans.app x)) W)
    (D.transport.sections.sec_naturality f ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x) W p)).trans ?_
  exact D.transport.sections.sec_map V'
    ((η.toStrongTrans.naturality f.left.op.toLoc).inv.toNatTrans.app x) W p

/-- The contracted section of two transported sections. -/
theorem ten_sec (V : Over U) :
    letI := H.monoidal ⟨(pur[O]).obj (op V.left)⟩
    ∀ (x y : H.diagram.obj ⟨(pur[O]).obj (op V.left)⟩) (W : Over V)
      (p : ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj x).torsor.sheaf.obj.obj
        (op (V.iteratedSliceForward.obj W)))
      (q : ((η.toStrongTrans.app ⟨op V.left⟩).toFunctor.obj y).torsor.sheaf.obj.obj
        (op (V.iteratedSliceForward.obj W))),
      sliceQuotientSectionMap (J := J.over U) (@Functor.LaxMonoidal.μ _ _ _ _ _ _
          ((slicePresentation U η ηcan).toStrongTrans.app ⟨op V⟩).toFunctor
          ((slicePresentation U η ηcan).braided ⟨op V⟩).toMonoidal.toLaxMonoidal x y) W
        (quotientPicardSection (J.over U)
          (arr[(O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d)]).left
          (arr[(O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d)]).right
          (arr[(O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d)]).hom V _ _ W
          (D.sec V x W p) (D.sec V y W q)) =
      D.sec V (x ⊗ y) W
        (sliceQuotientSectionMap (@Functor.LaxMonoidal.μ _ _ _ _ _ _
            (η.toStrongTrans.app ⟨op V.left⟩).toFunctor
            (η.braided ⟨op V.left⟩).toMonoidal.toLaxMonoidal x y) (V.iteratedSliceForward.obj W)
          (quotientPicardSection J (arr[O, d]).left (arr[O, d]).right (arr[O, d]).hom V.left _ _
            (V.iteratedSliceForward.obj W) p q)) := by
  intro x y W p q
  have hμ := @id_comp_comp_μ _ _ _ _ _ _ (H.monoidal ⟨(pur[O]).obj (op V.left)⟩)
    ((PicardStackDiagram.ofArrow J (arr[O, d])).monoidal ⟨op V.left⟩)
    ((PicardStackDiagram.ofArrow (J.over U)
      (arr[(O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d)])).monoidal ⟨op V⟩)
    (η.toStrongTrans.app ⟨op V.left⟩).toFunctor (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor
    (η.braided ⟨op V.left⟩).toMonoidal.toLaxMonoidal
    (ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal x y
  refine (congrArg (fun t => sliceQuotientSectionMap (J := J.over U) t W
    (quotientPicardSection (J.over U)
      (arr[(O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d)]).left
      (arr[(O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d)]).right
      (arr[(O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d)]).hom V _ _ W
      (D.sec V x W p) (D.sec V y W q))) hμ).trans ?_
  exact (congrArg (sliceQuotientSectionMap (J := J.over U)
    ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.map
      (@Functor.LaxMonoidal.μ _ _ (H.monoidal ⟨(pur[O]).obj (op V.left)⟩) _ _ _
        (η.toStrongTrans.app ⟨op V.left⟩).toFunctor
        (η.braided ⟨op V.left⟩).toMonoidal.toLaxMonoidal x y)) W)
    (D.transport.tensor V _ _ W p q)).trans
    (D.transport.sections.sec_map V (@Functor.LaxMonoidal.μ _ _ (H.monoidal ⟨(pur[O]).obj (op V.left)⟩) _ _ _
        (η.toStrongTrans.app ⟨op V.left⟩).toFunctor
        (η.braided ⟨op V.left⟩).toMonoidal.toLaxMonoidal x y) W _)

include hσ in
/-- The scalar comparison isomorphisms of a restricted presentation satisfy the scalar
presentation laws. -/
@[blueprint "slice_scalar_presentation_laws"]
theorem laws :
    ScalarPresentationLaws (J := J.over U) (O := O.over U)
      ((SheafOfModules.overFunctor O U).mapArrow.obj d) (H.reindex kₛ[O, U])
      (PicardStackDiagram.reindexTransition kₛ[O, U] h) (slicePresentation U η ηcan) D.iso := by
  let A := presentationGenerators d H h η σ hσ
  refine scalarPresentationLaws_mk (fun V e x W q => ?_) (fun V s t e x W q => ?_)
    (fun {V V'} f s e x W q => ?_) (fun V s x y W q q' => ?_)
  · obtain ⟨p, rfl⟩ := (D.sec_bijective V x W).2 q
    have hf := (congrArg (eqToHom (congrArg (fun l : (kₛ[O, U]).obj ((pur[(O.over U)]).obj (op V)) ⟶
        (kₛ[O, U]).obj ((pur[(O.over U)]).obj (op V)) => (H.diagram.map l.toLoc).toFunctor.obj x)
        (congrArg (kₛ[O, U]).map e)) ≫ ·)
      (reindex_mapId_hom_app (kₛ[O, U]) H.diagram ((pur[(O.over U)]).obj (op V)) x)).trans
      (eqToHom_trans_assoc _ _ _)
    refine (congrArg _ (D.gen V 1 x W p)).trans ((D.map_sec V _ W _).trans (congrArg _ ?_))
    exact (congrArg (fun f => A.map (b := op V.left) (j := V.iteratedSliceForward.obj W) f _)
      hf).trans (A.gen_one (op V.left) 1 rfl (scalarHom_one O.obj (op V.left)) x p)
  · obtain ⟨p, rfl⟩ := (D.sec_bijective V x W).2 q
    have hf := (congrArg (eqToHom (congrArg (fun l : (kₛ[O, U]).obj ((pur[(O.over U)]).obj (op V)) ⟶
        (kₛ[O, U]).obj ((pur[(O.over U)]).obj (op V)) => (H.diagram.map l.toLoc).toFunctor.obj x)
        (congrArg (kₛ[O, U]).map e)) ≫ ·)
      (reindex_mapComp_hom_app (kₛ[O, U]) H.diagram _ _ x)).trans
      (eqToHom_trans_assoc _ _ _)
    refine (congrArg _ (D.gen V (s * t) x W p)).trans ((D.map_sec V _ W _).trans ?_)
    refine Eq.trans (congrArg _ ?_) ((congrArg (fun r => sliceQuotientSectionMap (J := J.over U)
      ((D.iso V s).inv.app _) W (moduleScalarGen (J := J.over U) (O := O.over U) _ V s _ W r))
      (D.gen V t x W p)).trans (D.gen V s _ W _)).symm
    exact (congrArg (fun f => A.map (b := op V.left) (j := V.iteratedSliceForward.obj W) f _)
      hf).trans (A.gen_mul (op V.left) s t (s * t) rfl (scalarHom_mul O.obj (op V.left) s t) x p)
  · obtain ⟨p, rfl⟩ := (D.sec_bijective V x ((Over.map f).obj W)).2 q
    have hf := (congrArg₂ (fun a b => a ≫ eqToHom (congrArg (fun l :
        (kₛ[O, U]).obj ((pur[(O.over U)]).obj (op V)) ⟶ (kₛ[O, U]).obj ((pur[(O.over U)]).obj (op V')) =>
          (H.diagram.map l.toLoc).toFunctor.obj x) (congrArg (kₛ[O, U]).map e)) ≫ b)
      (reindex_mapComp_inv_app (kₛ[O, U]) H.diagram _ _ x)
      (reindex_mapComp_hom_app (kₛ[O, U]) H.diagram _ _ x)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((eqToHom_trans_assoc _ _ _).trans
        (eqToHom_trans_assoc _ _ _))))
    refine (congrArg _ ((congrArg _ (D.gen V s x _ p)).trans (D.res_sec f _ W _))).trans
      ((D.map_sec V' _ W _).trans ?_)
    refine Eq.trans (congrArg _ ?_) ((congrArg (fun r => sliceQuotientSectionMap (J := J.over U)
      ((D.iso V' _).inv.app _) W (moduleScalarGen (J := J.over U) (O := O.over U) _ V' _ _ W r))
      (D.res_sec f x W p)).trans (D.gen V' _ _ W _)).symm
    exact (congrArg (fun f => A.map (b := op V'.left) (j := V'.iteratedSliceForward.obj W) f _)
      hf).trans (A.gen_res (b := op V.left) (c := op V'.left) f.left.op s _ rfl
        (scalarHom_pure O.obj f.left.op s) (j := V'.iteratedSliceForward.obj W) x p)
  · obtain ⟨p, rfl⟩ := (D.sec_bijective V x W).2 q
    obtain ⟨p', rfl⟩ := (D.sec_bijective V y W).2 q'
    refine (congrArg₂ (fun r r' => sliceQuotientSectionMap (J := J.over U) _ W
      (sliceQuotientSectionMap (J := J.over U) _ W (quotientPicardSection (J.over U) _ _ _ V _ _ W
        r r'))) (D.gen V s x W p) (D.gen V s y W p')).trans ?_
    refine (congrArg _ (D.ten_sec V _ _ W _ _)).trans ((D.map_sec V _ W _).trans ?_)
    refine Eq.trans (congrArg _ (A.gen_ten (op V.left) s x y p p')) ((congrArg (fun r =>
      sliceQuotientSectionMap (J := J.over U) ((D.iso V s).inv.app _) W
        (moduleScalarGen (J := J.over U) (O := O.over U) _ V s _ W r))
      (D.ten_sec V x y W p p')).trans (D.gen V s _ W _)).symm

end SlicePresentationData

end HodgeAtoms.Stack
