module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_chain
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.chain_isomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.section_map_along
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_section_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence

/-!
# Restriction of scalar chains to a slice

A square of maps of arrows of modules, one side over the site and the other over a slice, gives a
square of morphisms of presented scalar diagrams commuting up to isomorphism.
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}}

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
local notation "Pushforward[" J ", " O ", " d ", " e "]" =>
  (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).Hom
    (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj e))
    (quotientPicardRestriction J _) (quotientPicardRestriction J _)


/-- The map on sections attached to a morphism compared with a pushforward is along the map of
arrows of the pushforward. -/
theorem IsScalarChain.isSectionMapAlong {d e : Arrow (SheafOfModules.{w} O)} {m : d ⟶ e}
    {H K : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    {k : K.Transition} {η : PresentedBy[J, O, H, h, d]} {κ : PresentedBy[J, O, K, k, e]}
    {g : Pushforward[J, O, d, e]} {σ : ScalarIsos[O, H, η, d]} {σ' : ScalarIsos[O, K, κ, e]}
    {hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g}
    {hσ : ScalarPresentationLaws d H h η σ} {hσ' : ScalarPresentationLaws e K k κ σ'}
    {cc : H.Hom K h k}
    {mod : Pseudofunctor.StrongTrans.Modification ((cc.reindex pur[O]).comp κ).toStrongTrans
      (η.comp g).toStrongTrans}
    (hc : IsScalarChain hg hσ hσ' cc mod) {b : Cᵒᵖ} (x : H.diagram.obj ⟨(pur[O]).obj b⟩) :
    IsSectionMapAlong ((SheafOfModules.toSheaf O).mapArrow.map m)
      (show sliceQuotientObjects J _ _ _ b.unop from (η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)
      (show sliceQuotientObjects J _ _ _ b.unop from (κ.toStrongTrans.app ⟨b⟩).toFunctor.obj
        ((cc.toStrongTrans.app ⟨(pur[O]).obj b⟩).toFunctor.obj x))
      (fun _ p => hc.sectionMap.val x p) := by
  have h₁ := (hg.isSectionMapAlong (U := b.unop) ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)).map
    ((presentationSquareIso mod hc.isIso b).inv.app x)
  have h₂ : (fun (W : Over b.unop)
      (p : ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x).torsor.sheaf.obj.obj (op W)) =>
        hc.sectionMap.val x p) = fun W p =>
          sliceQuotientSectionMap ((presentationSquareIso mod hc.isIso b).inv.app x) W
            (hg.sectionMap (U := b.unop) ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p) :=
    funext fun W => funext fun p =>
      (sliceQuotientSectionMap_hom_inv ((presentationSquareIso mod hc.isIso b).app x) W _).symm.trans
        (congrArg (sliceQuotientSectionMap ((presentationSquareIso mod hc.isIso b).inv.app x) W)
          (hc.iso_sectionMap x p))
  rw [h₂]
  exact h₁

/-- Two maps which are identities up to the equality of their targets with their sources commute with
equal maps. -/
theorem comp_eq_comp_of_heq_id {D : Type*} [Category* D] {X X' Y Y' : D} (p : X = Y) (p' : X' = Y')
    {i : X ⟶ Y} {i' : X' ⟶ Y'} (hi : HEq i (𝟙 X)) (hi' : HEq i' (𝟙 X')) {τ : Y ⟶ Y'} {τ' : X ⟶ X'}
    (h : HEq τ τ') : i ≫ τ = τ' ≫ i' := by
  subst p p'
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hi'
  exact (Category.id_comp _).trans ((eq_of_heq h).trans (Category.comp_id _).symm)

variable {U : C} [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]

set_option quotPrecheck false in
local notation "SliceTransport[" J ", " O ", " U ", " d "]" =>
  ((PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d)).reindex
      (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (GrothendieckTopology.over J U)
      ((SheafOfModules.toSheaf (Sheaf.over O U)).mapArrow.obj
        ((SheafOfModules.overFunctor O U).mapArrow.obj d)))
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (GrothendieckTopology.over J U) _)

/-- A composite of an identity functor and two equivalences is an equivalence. -/
theorem id_comp_comp_isEquivalence {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (F : A ⥤ B) (G : B ⥤ D) (hF : F.IsEquivalence) (hG : G.IsEquivalence) :
    (𝟭 A ⋙ F ⋙ G).IsEquivalence :=
  inferInstance

/-- The restriction of a scalar presentation to a slice is an equivalence. -/
theorem slicePresentation_isEquivalence {d : Arrow (SheafOfModules.{w} O)}
    {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    (η : PresentedBy[J, O, H, h, d]) (hη : PicardStackDiagram.IsEquivalence η)
    (ηcan : SliceTransport[J, O, U, d])
    (hcan : ∀ V : Over U, (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence) :
    PicardStackDiagram.IsEquivalence (slicePresentation U η ηcan) := by
  refine PicardStackDiagram.isEquivalence_of_app_isEquivalence _ fun X => ?_
  obtain ⟨⟨V⟩⟩ := X
  exact id_comp_comp_isEquivalence (η.toStrongTrans.app ⟨op V.left⟩).toFunctor
    (ηcan.toStrongTrans.app ⟨op V⟩).toFunctor (hη.app_isEquivalence ⟨op V.left⟩) (hcan V)

/-- Morphisms of presented scalar diagrams compared with the pushforwards along the four sides of
a commuting square, one side over the site and the other over a slice, form a square commuting up
to isomorphism. -/
@[blueprint "slice_scalar_chain_square"]
theorem IsScalarChain.slice_square_isIsomorphic {d e : Arrow (SheafOfModules.{w} O)} {m : d ⟶ e}
    {dU eU : Arrow (SheafOfModules.{w} (O.over U))} {mU : dU ⟶ eU}
    {t : (SheafOfModules.overFunctor O U).mapArrow.obj d ⟶ dU}
    {t' : (SheafOfModules.overFunctor O U).mapArrow.obj e ⟶ eU}
    (hsq : (SheafOfModules.overFunctor O U).mapArrow.map m ≫ t' = t ≫ mU)
    {H K : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    {k : K.Transition} {η : PresentedBy[J, O, H, h, d]} {κ : PresentedBy[J, O, K, k, e]}
    {σ : ScalarIsos[O, H, η, d]} {σ' : ScalarIsos[O, K, κ, e]}
    {hσ : ScalarPresentationLaws d H h η σ} {hσ' : ScalarPresentationLaws e K k κ σ'}
    {ηcan : SliceTransport[J, O, U, d]} {κcan : SliceTransport[J, O, U, e]}
    (D : SlicePresentationData U η ηcan σ) (D' : SlicePresentationData U κ κcan σ')
    {HU KU : PicardStackDiagram (Grothendieck (scalarMonoids (O.over U).obj))}
    {hU : HU.Transition} {kU : KU.Transition} {ηU : PresentedBy[(J.over U), (O.over U), HU, hU, dU]}
    {κU : PresentedBy[(J.over U), (O.over U), KU, kU, eU]} {σU : ScalarIsos[(O.over U), HU, ηU, dU]}
    {σU' : ScalarIsos[(O.over U), KU, κU, eU]} {hσU : ScalarPresentationLaws dU HU hU ηU σU}
    {hσU' : ScalarPresentationLaws eU KU kU κU σU'}
    {g : Pushforward[J, O, d, e]}
    {hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g}
    {cc : H.Hom K h k}
    {mod : Pseudofunctor.StrongTrans.Modification ((cc.reindex pur[O]).comp κ).toStrongTrans
      (η.comp g).toStrongTrans}
    (hc : IsScalarChain hg hσ hσ' cc mod)
    {gU : Pushforward[(J.over U), (O.over U), dU, eU]}
    {hgU : IsAdditiveQuotientPushforward (J.over U)
      ((SheafOfModules.toSheaf (O.over U)).mapArrow.map mU) gU}
    {ccU : HU.Hom KU hU kU}
    {modU : Pseudofunctor.StrongTrans.Modification ((ccU.reindex pur[O.over U]).comp κU).toStrongTrans
      (ηU.comp gU).toStrongTrans}
    (hcU : IsScalarChain hgU hσU hσU' ccU modU)
    {gt : Pushforward[(J.over U), (O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj d), dU]}
    {hgt : IsAdditiveQuotientPushforward (J.over U)
      ((SheafOfModules.toSheaf (O.over U)).mapArrow.map t) gt}
    {a : (H.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).Hom HU
      (PicardStackDiagram.reindexTransition _ h) hU}
    {moda : Pseudofunctor.StrongTrans.Modification ((a.reindex pur[O.over U]).comp ηU).toStrongTrans
      ((slicePresentation U η ηcan).comp gt).toStrongTrans}
    (ha : IsScalarChain hgt (D.laws hσ) hσU a moda)
    {gt' : Pushforward[(J.over U), (O.over U), ((SheafOfModules.overFunctor O U).mapArrow.obj e), eU]}
    {hgt' : IsAdditiveQuotientPushforward (J.over U)
      ((SheafOfModules.toSheaf (O.over U)).mapArrow.map t') gt'}
    {a' : (K.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).Hom KU
      (PicardStackDiagram.reindexTransition _ k) kU}
    {moda' : Pseudofunctor.StrongTrans.Modification
      ((a'.reindex pur[O.over U]).comp κU).toStrongTrans
      ((slicePresentation U κ κcan).comp gt').toStrongTrans}
    (ha' : IsScalarChain hgt' (D'.laws hσ') hσU' a' moda')
    (hκU : PicardStackDiagram.IsEquivalence κU) :
    ((cc.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).comp
      a').IsIsomorphic (a.comp ccU) := by
  obtain ⟨r, hr⟩ := exists_slice_sectionMap D D' hσ hσ' hc.sectionMap
  have hL : (SheafOfModules.toSheaf (O.over U)).mapArrow.map
      ((SheafOfModules.overFunctor O U).mapArrow.map m ≫ t') =
      (SheafOfModules.toSheaf (O.over U)).mapArrow.map
        ((SheafOfModules.overFunctor O U).mapArrow.map m) ≫
      (SheafOfModules.toSheaf (O.over U)).mapArrow.map t' :=
    CategoryTheory.Functor.map_comp _ _ _
  have hR : (SheafOfModules.toSheaf (O.over U)).mapArrow.map
      ((SheafOfModules.overFunctor O U).mapArrow.map m ≫ t') =
      (SheafOfModules.toSheaf (O.over U)).mapArrow.map t ≫
        (SheafOfModules.toSheaf (O.over U)).mapArrow.map mU :=
    (congrArg _ hsq).trans (CategoryTheory.Functor.map_comp _ _ _)
  refine isIsomorphic_of_presented_sectionMap hκU (r.comp ha'.sectionMap)
    (ha.sectionMap.comp hcU.sectionMap) fun b x => ?_
  have h₁ := (hc.isSectionMapAlong (b := op b.unop.left) x).slice
    (τ := (SheafOfModules.toSheaf (O.over U)).mapArrow.map
      ((SheafOfModules.overFunctor O U).mapArrow.map m))
    (comp_eq_comp_of_heq_id D.transport.base D'.transport.base D.transport.incl_heq
      D'.transport.incl_heq HEq.rfl) D.transport.sections D'.transport.sections
    (V := b.unop) (t' := fun W p => r.val (b := b) (j := W) x p) (fun W p => hr b.unop x W p)
  have h₂ := h₁.comp hL (ha'.isSectionMapAlong (b := b)
    (((cc.reindex (Grothendieck.pre (scalarMonoids O.obj)
      (Over.forget U).op)).toStrongTrans.app ⟨(pur[O.over U]).obj b⟩).toFunctor.obj x))
  have h₃ := (ha.isSectionMapAlong (b := b) x).comp hR (hcU.isSectionMapAlong (b := b)
    ((a.toStrongTrans.app ⟨(pur[O.over U]).obj b⟩).toFunctor.obj x))
  obtain ⟨i, hi⟩ := h₂.exists_iso h₃
  refine ⟨i, fun W p => ?_⟩
  exact (congrArg (sliceQuotientSectionMap (J := J.over U) i.hom W)
    (ScalarSectionMap.comp_val r ha'.sectionMap x p)).trans
      ((hi W p).trans (ScalarSectionMap.comp_val ha.sectionMap hcU.sectionMap x p).symm)

end HodgeAtoms.Stack
