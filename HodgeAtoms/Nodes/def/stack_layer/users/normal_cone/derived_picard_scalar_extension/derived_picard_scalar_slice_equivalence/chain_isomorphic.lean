module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_chain
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.scalar_section_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_functor_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence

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

section Single

variable {d e : Arrow (SheafOfModules.{w} O)} {m : d ⟶ e}
  {H K : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
  {k : K.Transition} {η : PresentedBy[J, O, H, h, d]} {κ : PresentedBy[J, O, K, k, e]} {g : Pushforward[J, O, d, e]}
  {σ : ScalarIsos[O, H, η, d]} {σ' : ScalarIsos[O, K, κ, e]}

variable {hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g}
  {hσ : ScalarPresentationLaws d H h η σ} {hσ' : ScalarPresentationLaws e K k κ σ'}
  {cc : H.Hom K h k}
  {mod : Pseudofunctor.StrongTrans.Modification ((cc.reindex pur[O]).comp κ).toStrongTrans
    (η.comp g).toStrongTrans}

/-- The map on sections attached to a morphism compared with a pushforward. -/
noncomputable def IsScalarChain.sectionMap (hc : IsScalarChain hg hσ hσ' cc mod) :
    ScalarSectionMap (presentationGenerators d H h η σ hσ)
      (presentationGenerators e K k κ σ' hσ') cc where
  val x p := presentationSectionMap hg mod hc.isIso x p
  map_val f p := presentationSectionMap_map hg mod hc.isIso f p
  res_val {b c} g j x p := presentationSectionMap_res hg mod hc.isIso g x p
  ten_val {b W} x y p p' := presentationSectionMap_ten hg mod hc.isIso b W x y p p' hc.monoidal
  gen_val b s W x p := hc.gen b s x p

/-- The value of the comparison carries the image of a section under the map of sections to its
image in the pushforward. -/
theorem IsScalarChain.iso_sectionMap (hc : IsScalarChain hg hσ hσ' cc mod) {b : Cᵒᵖ}
    {W : Over b.unop} (x : H.diagram.obj ⟨(pur[O]).obj b⟩)
    (p : (presentationGenerators d H h η σ hσ).sec b W x) :
    sliceQuotientSectionMap ((presentationSquareIso mod hc.isIso b).hom.app x) W
        (hc.sectionMap.val x p) =
      hg.sectionMap (U := b.unop) ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p :=
  sliceQuotientSectionMap_inv_hom ((presentationSquareIso mod hc.isIso b).app x) W _

/-- Morphisms between presented diagrams with maps on sections are isomorphic when their values
are isomorphic, after the presentation of the target, by isomorphisms carrying one map to the
other. -/
@[blueprint "scalar_isomorphic_of_presented_section_map"]
theorem isIsomorphic_of_presented_sectionMap (hκ : PicardStackDiagram.IsEquivalence κ)
    {a a' : H.Hom K h k}
    (q : ScalarSectionMap (presentationGenerators d H h η σ hσ)
      (presentationGenerators e K k κ σ' hσ') a)
    (q' : ScalarSectionMap (presentationGenerators d H h η σ hσ)
      (presentationGenerators e K k κ σ' hσ') a')
    (hE : ∀ (b : Cᵒᵖ) (x : H.diagram.obj ⟨(pur[O]).obj b⟩),
      ∃ E : (κ.toStrongTrans.app ⟨b⟩).toFunctor.obj
          ((a.toStrongTrans.app ⟨(pur[O]).obj b⟩).toFunctor.obj x) ≅
        (κ.toStrongTrans.app ⟨b⟩).toFunctor.obj
          ((a'.toStrongTrans.app ⟨(pur[O]).obj b⟩).toFunctor.obj x),
        ∀ (W : Over b.unop) (p : (presentationGenerators d H h η σ hσ).sec b W x),
          sliceQuotientSectionMap E.hom W (q.val x p) = q'.val x p) :
    a.IsIsomorphic a' := by
  refine isIsomorphic_of_sectionMap q q' (fun g W x => presentationGenerators_res_surjective hσ g W x)
    (fun b x {y} f f' hff => ?_) (fun b s x {y} f f' hff => ?_) (fun b x y {z} f f' hff => ?_)
    (fun b x => ?_)
  · exact presentationGenerators_hom_ext hσ' hκ
      (fun W => (presentationGenerators d H h η σ hσ).sec b W x)
      (sliceQuotient_sections_local J _ _ _ b.unop _) (fun W p => q.val x p) f f' hff
  · exact presentationGenerators_hom_ext hσ' hκ
      (fun W => (presentationGenerators d H h η σ hσ).sec b W x)
      (sliceQuotient_sections_local J _ _ _ b.unop _)
      (fun W p => q.val _ ((presentationGenerators d H h η σ hσ).gen b s x p)) f f' hff
  · exact presentationGenerators_tensor_ext hσ' hκ
      (fun W => (presentationGenerators d H h η σ hσ).sec b W x)
      (fun W => (presentationGenerators d H h η σ hσ).sec b W y)
      (sliceQuotient_sections_local J _ _ _ b.unop _)
      (sliceQuotient_sections_local J _ _ _ b.unop _) (fun W p => q.val x p)
      (fun W p => q.val y p) f f' hff
  · obtain ⟨E, hE⟩ := hE b x
    have hf : (κ.toStrongTrans.app ⟨b⟩).toFunctor.IsEquivalence := hκ.app_isEquivalence ⟨b⟩
    refine ⟨(κ.toStrongTrans.app ⟨b⟩).toFunctor.preimageIso E, fun W p => ?_⟩
    exact (congrArg (fun f => sliceQuotientSectionMap f W (q.val x p))
      ((κ.toStrongTrans.app ⟨b⟩).toFunctor.map_preimage E.hom)).trans (hE W p)

end Single

/-- A morphism of a presented diagram to itself compared with the pushforward along the identity
is isomorphic to the identity. -/
@[blueprint "scalar_chain_identity"]
theorem IsScalarChain.isIsomorphic_id {d : Arrow (SheafOfModules.{w} O)} {m : d ⟶ d} (hm : m = 𝟙 d)
    {H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    {η : PresentedBy[J, O, H, h, d]} {g : Pushforward[J, O, d, d]} {σ : ScalarIsos[O, H, η, d]}
    {hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g}
    {hσ : ScalarPresentationLaws d H h η σ} {cc : H.Hom H h h}
    {mod : Pseudofunctor.StrongTrans.Modification ((cc.reindex pur[O]).comp η).toStrongTrans
      (η.comp g).toStrongTrans}
    (hη : PicardStackDiagram.IsEquivalence η) (hc : IsScalarChain hg hσ hσ cc mod) :
    cc.IsIsomorphic PicardStackMorphism.id := by
  have hs : (SheafOfModules.toSheaf O).mapArrow.map m = 𝟙 _ := by
    rw [hm]; exact CategoryTheory.Functor.map_id _ _
  refine isIsomorphic_of_presented_sectionMap hη hc.sectionMap
    (ScalarSectionMap.id (presentationGenerators d H h η σ hσ)) fun b x => ?_
  obtain ⟨i, hi⟩ := hg.exists_id_iso hs (U := b.unop) ((η.toStrongTrans.app ⟨b⟩).toFunctor.obj x)
  refine ⟨(presentationSquareIso mod hc.isIso b).app x ≪≫ i, fun W p => ?_⟩
  refine Eq.trans ?_ (ScalarSectionMap.id_val (presentationGenerators d H h η σ hσ) x p).symm
  exact (congrArg (sliceQuotientSectionMap i.hom W) (hc.iso_sectionMap x p)).trans (hi W p)

/-- A morphism of presented diagrams compared with the pushforward along a composite is isomorphic
to the composite of morphisms compared with the pushforwards along the factors. -/
@[blueprint "scalar_chain_composition"]
theorem IsScalarChain.isIsomorphic_comp {d₁ d₂ d₃ : Arrow (SheafOfModules.{w} O)}
    {m : d₁ ⟶ d₂} {m' : d₂ ⟶ d₃} {m'' : d₁ ⟶ d₃} (hm : m'' = m ≫ m')
    {H₁ H₂ H₃ : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h₁ : H₁.Transition}
    {h₂ : H₂.Transition} {h₃ : H₃.Transition} {η₁ : PresentedBy[J, O, H₁, h₁, d₁]}
    {η₂ : PresentedBy[J, O, H₂, h₂, d₂]} {η₃ : PresentedBy[J, O, H₃, h₃, d₃]} {g : Pushforward[J, O, d₁, d₂]}
    {g' : Pushforward[J, O, d₂, d₃]} {g'' : Pushforward[J, O, d₁, d₃]} {σ₁ : ScalarIsos[O, H₁, η₁, d₁]}
    {σ₂ : ScalarIsos[O, H₂, η₂, d₂]} {σ₃ : ScalarIsos[O, H₃, η₃, d₃]}
    {hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g}
    {hg' : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m') g'}
    {hg'' : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m'') g''}
    {hσ₁ : ScalarPresentationLaws d₁ H₁ h₁ η₁ σ₁} {hσ₂ : ScalarPresentationLaws d₂ H₂ h₂ η₂ σ₂}
    {hσ₃ : ScalarPresentationLaws d₃ H₃ h₃ η₃ σ₃} {cc : H₁.Hom H₂ h₁ h₂} {cc' : H₂.Hom H₃ h₂ h₃}
    {cc'' : H₁.Hom H₃ h₁ h₃}
    {mod : Pseudofunctor.StrongTrans.Modification ((cc.reindex pur[O]).comp η₂).toStrongTrans
      (η₁.comp g).toStrongTrans}
    {mod' : Pseudofunctor.StrongTrans.Modification ((cc'.reindex pur[O]).comp η₃).toStrongTrans
      (η₂.comp g').toStrongTrans}
    {mod'' : Pseudofunctor.StrongTrans.Modification ((cc''.reindex pur[O]).comp η₃).toStrongTrans
      (η₁.comp g'').toStrongTrans}
    (hη₃ : PicardStackDiagram.IsEquivalence η₃) (hc : IsScalarChain hg hσ₁ hσ₂ cc mod)
    (hc' : IsScalarChain hg' hσ₂ hσ₃ cc' mod') (hc'' : IsScalarChain hg'' hσ₁ hσ₃ cc'' mod'') :
    cc''.IsIsomorphic (cc.comp cc') := by
  have hs : (SheafOfModules.toSheaf O).mapArrow.map m'' =
      (SheafOfModules.toSheaf O).mapArrow.map m ≫ (SheafOfModules.toSheaf O).mapArrow.map m' := by
    rw [hm]; exact CategoryTheory.Functor.map_comp _ _ _
  refine isIsomorphic_of_presented_sectionMap hη₃ hc''.sectionMap
    (hc.sectionMap.comp hc'.sectionMap) fun b x => ?_
  obtain ⟨i, hi⟩ := hg.exists_comp_iso hs hg' hg'' (U := b.unop)
    ((η₁.toStrongTrans.app ⟨b⟩).toFunctor.obj x)
  let j := (presentationSquareIso mod hc.isIso b).app x
  let j' := (presentationSquareIso mod' hc'.isIso b).app
    ((cc.toStrongTrans.app ⟨(pur[O]).obj b⟩).toFunctor.obj x)
  refine ⟨(presentationSquareIso mod'' hc''.isIso b).app x ≪≫ i ≪≫
    (g'.toStrongTrans.app ⟨b⟩).toFunctor.mapIso j.symm ≪≫ j'.symm, fun W p => ?_⟩
  refine Eq.trans ?_ (ScalarSectionMap.comp_val hc.sectionMap hc'.sectionMap x p).symm
  have h1 : sliceQuotientSectionMap i.hom W (sliceQuotientSectionMap
      ((presentationSquareIso mod'' hc''.isIso b).hom.app x) W (hc''.sectionMap.val x p)) =
      hg'.sectionMap (U := b.unop) ((g.toStrongTrans.app ⟨b⟩).toFunctor.obj
        ((η₁.toStrongTrans.app ⟨b⟩).toFunctor.obj x)) W
        (hg.sectionMap (U := b.unop) ((η₁.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p) :=
    (congrArg (sliceQuotientSectionMap i.hom W) (hc''.iso_sectionMap x p)).trans (hi W p)
  have h2 : sliceQuotientSectionMap ((g'.toStrongTrans.app ⟨b⟩).toFunctor.map j.inv) W
      (hg'.sectionMap (U := b.unop) ((g.toStrongTrans.app ⟨b⟩).toFunctor.obj
        ((η₁.toStrongTrans.app ⟨b⟩).toFunctor.obj x)) W
        (hg.sectionMap (U := b.unop) ((η₁.toStrongTrans.app ⟨b⟩).toFunctor.obj x) W p)) =
      hg'.sectionMap (U := b.unop) _ W (hc.sectionMap.val x p) :=
    hg'.sectionMap_map j.inv W _
  exact congrArg (sliceQuotientSectionMap j'.inv W)
    ((congrArg (sliceQuotientSectionMap ((g'.toStrongTrans.app ⟨b⟩).toFunctor.map j.inv) W)
      h1).trans h2)

/-- A morphism of presented diagrams compared with a pushforward which is an equivalence is an
equivalence. -/
@[blueprint "scalar_chain_equivalence"]
theorem IsScalarChain.isEquivalence {d e : Arrow (SheafOfModules.{w} O)} {m : d ⟶ e}
    {H K : PicardStackDiagram (Grothendieck (scalarMonoids O.obj))} {h : H.Transition}
    {k : K.Transition} {η : PresentedBy[J, O, H, h, d]} {κ : PresentedBy[J, O, K, k, e]}
    {g : Pushforward[J, O, d, e]} {σ : ScalarIsos[O, H, η, d]} {σ' : ScalarIsos[O, K, κ, e]}
    {hg : IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map m) g}
    {hσ : ScalarPresentationLaws d H h η σ} {hσ' : ScalarPresentationLaws e K k κ σ'}
    {cc : H.Hom K h k}
    {mod : Pseudofunctor.StrongTrans.Modification ((cc.reindex pur[O]).comp κ).toStrongTrans
      (η.comp g).toStrongTrans}
    (hη : PicardStackDiagram.IsEquivalence η) (hκ : PicardStackDiagram.IsEquivalence κ)
    (hc : IsScalarChain hg hσ hσ' cc mod) (hge : PicardStackDiagram.IsEquivalence g) :
    PicardStackDiagram.IsEquivalence cc := by
  refine PicardStackDiagram.isEquivalence_of_app_isEquivalence cc fun X => ?_
  obtain ⟨⟨b, ⟨⟩⟩⟩ := X
  have h₁ : (η.toStrongTrans.app ⟨b⟩).toFunctor.IsEquivalence := hη.app_isEquivalence ⟨b⟩
  have h₂ : (κ.toStrongTrans.app ⟨b⟩).toFunctor.IsEquivalence := hκ.app_isEquivalence ⟨b⟩
  have h₃ : (g.toStrongTrans.app ⟨b⟩).toFunctor.IsEquivalence := hge.app_isEquivalence ⟨b⟩
  have h₄ : ((cc.toStrongTrans.app ⟨(pur[O]).obj b⟩).toFunctor ⋙
      (κ.toStrongTrans.app ⟨b⟩).toFunctor).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (presentationSquareIso mod hc.isIso b).symm
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₃)
  exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _
    (cc.toStrongTrans.app ⟨(pur[O]).obj b⟩).toFunctor (κ.toStrongTrans.app ⟨b⟩).toFunctor h₂ h₄

end HodgeAtoms.Stack
