module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSection
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_tensor_law.api

/-!
# The slice transport with values in a given form of the restricted arrow

The restriction to `C/U` of the arrow of abelian sheaves of a map of modules can be written in
several ways. The slice transport, its action on sections and its compatibility with scalars are
stated for an arbitrary arrow `Y` equal to the restricted arrow, so that they can be used for the
arrow of abelian sheaves of the restricted map of modules.
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {U : C}
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

set_option quotPrecheck false in
local notation "arr[" O ", " d "]" => (SheafOfModules.toSheaf O).mapArrow.obj d
set_option quotPrecheck false in
local notation "over[" J ", " U ", " a "]" =>
  (GrothendieckTopology.overPullback J AddCommGrpCat U).mapArrow.obj a
set_option quotPrecheck false in
local notation "SliceTransport[" J ", " U ", " a ", " Y "]" =>
  ((PicardStackDiagram.ofArrow J a).reindex (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (GrothendieckTopology.over J U) Y)
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (GrothendieckTopology.over J U) _)

/-- The slice transport with values in the quotient diagram of an arrow `Y` equal to the restricted
arrow, with its action on sections and its compatibility with the contracted sections and with
given scalar endofunctors of the fibres of the quotient diagram of `Y`. -/
@[blueprint "slice_transport_data"]
structure SliceTransportData {d : Arrow (SheafOfModules.{w} O)}
    {Y : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    (ms : ∀ (V : Over U) (_ : O.obj.obj (op V.left)),
      sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V)
    (msgen : ∀ (V : Over U) (s : O.obj.obj (op V.left))
      (x : sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V) (W : Over V)
      (_ : x.torsor.sheaf.obj.obj (op W)), ((ms V s).obj x).torsor.sheaf.obj.obj (op W))
    (ηcan : SliceTransport[J, U, arr[O, d], Y]) where
  base : over[J, U, arr[O, d]] = Y
  transport_heq : HEq ηcan (quotientPicardSliceRestriction J U (arr[O, d]))
  /-- The identification of the restricted arrow with `Y`. -/
  incl : over[J, U, arr[O, d]] ⟶ Y
  incl_heq : HEq incl (𝟙 (over[J, U, arr[O, d]]))
  /-- The transport of sections. -/
  sections : SliceSections J U (arr[O, d]) incl ηcan.toStrongTrans
  tensor (V : Over U) (x y : sliceQuotientObjects J (arr[O, d]).left (arr[O, d]).right (arr[O, d]).hom
      V.left) (W : Over V) :
    letI : MonoidalCategory (sliceQuotientObjects J (arr[O, d]).left (arr[O, d]).right (arr[O, d]).hom
        V.left) :=
      (PicardStackDiagram.ofArrow J (arr[O, d])).monoidal ⟨op V.left⟩
    letI : MonoidalCategory (sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V) :=
      (PicardStackDiagram.ofArrow (J.over U) Y).monoidal ⟨op V⟩
    let F : sliceQuotientObjects J (arr[O, d]).left (arr[O, d]).right (arr[O, d]).hom V.left ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V :=
      (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor
    ∀ (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)))
      (q : y.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
      (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F
        ((ηcan.braided ⟨op V⟩).toMonoidal.toLaxMonoidal) x y).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection (J.over U) Y.left Y.right Y.hom V (F.obj x) (F.obj y) W
            (sections.sec V x W p) (sections.sec V y W q)) =
        sections.sec V (MonoidalCategoryStruct.tensorObj x y) W
          (quotientPicardSection J (arr[O, d]).left (arr[O, d]).right (arr[O, d]).hom V.left x y
            (V.iteratedSliceForward.obj W) p q)
  /-- The compatibility of the transport with the scalar endofunctors. -/
  scalarIso (V : Over U) (s : O.obj.obj (op V.left)) :
    moduleScalar d.hom V.left s ⋙ (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor ≅
      (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor ⋙ ms V s
  gen (V : Over U) (s : O.obj.obj (op V.left))
    (x : sliceQuotientObjects J (arr[O, d]).left (arr[O, d]).right (arr[O, d]).hom V.left)
    (W : Over V) (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    ((scalarIso V s).inv.app x).toIso.hom.hom.hom.app (op W)
        (msgen V s ((ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.obj x) W (sections.sec V x W p)) =
      sections.sec V ((moduleScalar d.hom V.left s).obj x) W
        (moduleScalarGen d.hom V.left s x (V.iteratedSliceForward.obj W) p)

/-- The slice transport exists with values in the quotient diagram of every arrow equal to the
restricted arrow, for the scalar endofunctors of the restricted map of modules. -/
@[blueprint "slice_transport_data_exists"]
theorem exists_sliceTransportData (U : C)
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d : Arrow (SheafOfModules.{w} O)} {Y : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    (p : over[J, U, arr[O, d]] = Y)
    (ms : ∀ (V : Over U) (_ : O.obj.obj (op V.left)),
      sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V)
    (hms : HEq ms (fun (V : Over U) (s : O.obj.obj (op V.left)) => sliceModuleScalar d.hom V s))
    (msgen : ∀ (V : Over U) (s : O.obj.obj (op V.left))
      (x : sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V) (W : Over V)
      (_ : x.torsor.sheaf.obj.obj (op W)), ((ms V s).obj x).torsor.sheaf.obj.obj (op W))
    (hgen : HEq msgen (fun (V : Over U) (s : O.obj.obj (op V.left))
      (x : sliceQuotientObjects (J.over U) (((SheafOfModules.toSheaf O).obj d.left).over U)
        (((SheafOfModules.toSheaf O).obj d.right).over U)
        ((J.overPullback AddCommGrpCat.{w} U).map ((SheafOfModules.toSheaf O).map d.hom)) V)
      (W : Over V) (r : x.torsor.sheaf.obj.obj (op W)) => sliceModuleScalarGen d.hom V s x W r)) :
    ∃ ηcan : SliceTransport[J, U, arr[O, d], Y],
      Nonempty (SliceTransportData (d := d) ms msgen ηcan) := by
  subst p
  obtain rfl := eq_of_heq hms
  obtain rfl := eq_of_heq hgen
  refine ⟨quotientPicardSliceRestriction J U (arr[O, d]), ?_⟩
  obtain ⟨S, hS⟩ := exists_sliceSections J U (arr[O, d]) _
    (quotientPicardSliceTensorLaw_restriction J U (arr[O, d]))
  choose ρ hρ using fun (V : Over U) (s : O.obj.obj (op V.left)) => S.exists_moduleScalar_iso V s
  exact ⟨⟨rfl, HEq.rfl, 𝟙 _, HEq.rfl, S, hS, ρ, hρ⟩⟩

namespace SliceTransportData

variable {d : Arrow (SheafOfModules.{w} O)} {Y : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    {ms : ∀ (V : Over U) (_ : O.obj.obj (op V.left)),
      sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V}
    {msgen : ∀ (V : Over U) (s : O.obj.obj (op V.left))
      (x : sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V) (W : Over V)
      (_ : x.torsor.sheaf.obj.obj (op W)), ((ms V s).obj x).torsor.sheaf.obj.obj (op W)}
    {ηcan : SliceTransport[J, U, arr[O, d], Y]} (D : SliceTransportData (d := d) ms msgen ηcan)

include D

/-- The identification of the restricted arrow with `Y` followed by a map is that map. -/
theorem incl_comp {Z : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} {f : Y ⟶ Z}
    {q : over[J, U, arr[O, d]] ⟶ Z} (h : HEq f q) : D.incl ≫ f = q := by
  obtain ⟨base, -, incl, hi, -⟩ := D
  subst base
  obtain rfl := eq_of_heq hi
  exact (Category.id_comp _).trans (eq_of_heq h)

/-- On fibres, the slice transport is an equivalence. -/
theorem app_isEquivalence (V : Over U) :
    (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence := by
  obtain ⟨base, h, -⟩ := D
  subst base
  obtain rfl := eq_of_heq h
  rw [quotientPicardSliceRestriction_eq]
  exact abelianQuotientStackSliceRestriction_app_isEquivalence J _ _ _ U V

/-- On fibres, the slice transport followed by a pushforward is the transport of quotient torsors
followed by the pushforward. -/
theorem app_comp_pushforward {Z : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} {f : Y ⟶ Z}
    {q : over[J, U, arr[O, d]] ⟶ Z} (hq : HEq f q) (V : Over U) :
    (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor ⋙
        QuotientObject.pushforward (J := (J.over U).over V)
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map f).left
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map f).right
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map f).w.symm =
      fwdFunctor J (arr[O, d]).left (arr[O, d]).right (arr[O, d]).hom U V ⋙
        QuotientObject.pushforward (J := (J.over U).over V)
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map q).left
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map q).right
          (((J.over U).overPullback AddCommGrpCat.{w} V).mapArrow.map q).w.symm := by
  obtain ⟨base, h, -⟩ := D
  subst base
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq hq
  refine congrArg (· ⋙ _) ?_
  rw [quotientPicardSliceRestriction_eq]
  exact abelianQuotientStackSliceRestriction_app_toFunctor J _ _ _ U V

/-- A comparison with the slice transport followed by a pushforward from `Y` is a comparison with
the chosen slice transport followed by a pushforward from the restricted arrow. -/
theorem exists_pushforward_isIsomorphic {Z : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} {f : Y ⟶ Z}
    {q : over[J, U, arr[O, d]] ⟶ Z} (hq : HEq f q)
    {g : (PicardStackDiagram.ofArrow (J.over U) Y).Hom (PicardStackDiagram.ofArrow (J.over U) Z)
      (quotientPicardRestriction (J.over U) Y) (quotientPicardRestriction (J.over U) Z)}
    (hg : IsAdditiveQuotientPushforward (J.over U) f g) :
    ∃ gt : (PicardStackDiagram.ofArrow (J.over U) (over[J, U, arr[O, d]])).Hom
        (PicardStackDiagram.ofArrow (J.over U) Z)
        (quotientPicardRestriction (J.over U) _) (quotientPicardRestriction (J.over U) Z),
      IsAdditiveQuotientPushforward (J.over U) q gt ∧
      ∀ {P P' : PicardStackDiagram (Over U)ᵒᵖ} {hP : P.Transition} {hP' : P'.Transition}
        (κ : P.Hom P' hP hP')
        (η : P'.Hom ((PicardStackDiagram.ofArrow J (arr[O, d])).reindex (Over.forget U).op) hP'
          (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _)))
        {c : P.Hom (PicardStackDiagram.ofArrow (J.over U) Z) hP (quotientPicardRestriction _ Z)},
        c.IsIsomorphic ((κ.comp (η.comp ηcan)).comp g) →
          c.IsIsomorphic ((κ.comp (η.comp
            (quotientPicardSliceRestriction J U (arr[O, d])))).comp gt) := by
  obtain ⟨base, h, -⟩ := D
  subst base
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq hq
  exact ⟨g, hg, fun _ _ _ hc => hc⟩

end SliceTransportData

end HodgeAtoms.Stack
