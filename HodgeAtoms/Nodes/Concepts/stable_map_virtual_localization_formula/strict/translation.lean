module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.from_labelled.api
public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.translated
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "J" G:max => (yonedaGrp.obj G).singleObjSection.toFunctor
local notation "F[" G "," B "]" => (J G).toPseudofunctor.comp B

section Translation

variable {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
        MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U, IsGroupoid ((F[G,B]).obj ⟨U⟩))
    (hS : (F[G,B]).IsStack (Scheme.fppfTopology.over S))
    (s : StrictSliceGroupAction G F[G,B])
    (τ : ∀ (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base)),
      (labelledTotalInclusion B (J G)).obj (s.totalObj x g) ⟶
        (labelledTotalInclusion B (J G)).obj x)

local notation "Pt" => CoGrothendieck.map (groupSchemeActionProjectionPseudofunctor G.X
    (StackOver.ofSlice F[G,B] hG hS)) ⋙ sliceExtensionTotalComparison F[G,B]
local notation "Mv" => CoGrothendieck.map (sliceExtensionActionMorphism hG hS s) ⋙
    sliceExtensionTotalComparison F[G,B]
local notation "I_B" => labelledTotalInclusion B (J G)

/-- The labelled arrows from the strict translates are natural at points of the action product. -/
theorem strictTranslation_natural
    (hn : ∀ {x y : (F[G,B]).CoGrothendieck} (f : x ⟶ y)
      {g : (yonedaGrp.obj G).obj (op x.base)} {k : (yonedaGrp.obj G).obj (op y.base)}
      (hg : (yonedaGrp.obj G).map f.base.op k = g),
      (labelledTotalInclusion B (J G)).map (s.totalMap f hg) ≫ τ y k =
        τ x g ≫ (labelledTotalInclusion B (J G)).map f)
    {z z' : (groupSchemeActionProduct G.X
      (StackOver.ofSlice F[G,B] hG hS)).X.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ z') :
    (I_B).map ((Mv).map f) ≫
        τ ((Pt).obj z') (sliceExtensionActionGroupPoint hG hS z'.base z'.fiber) =
      τ ((Pt).obj z) (sliceExtensionActionGroupPoint hG hS z.base z.fiber) ≫
        (I_B).map ((Pt).map f) := by
  obtain ⟨hg, he⟩ := sliceExtensionActionMorphism_totalComparison_map hG hS s f
  rw [he]
  exact hn ((Pt).map f) hg

/-- The strict image of the unit comparison at an object of the total category. -/
def IsStrictUnitImage (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base))
    {a a' : (F[G,B]).CoGrothendieck} (f : a ⟶ a') : Prop :=
  HEq f ((CoGrothendieck.ι F[G,B] x.base).map
    (((s.fiberAction_V x.base ▸ (s.fiberAction x.base).ρ g).asHom).toFunctor.map
      (((F[G,B]).mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber)))

/-- Being the strict image of the unit comparison is the stated equality of arrows. -/
theorem isStrictUnitImage_iff (x : (F[G,B]).CoGrothendieck)
    (g : (yonedaGrp.obj G).obj (op x.base))
    {a a' : (F[G,B]).CoGrothendieck} (f : a ⟶ a') :
    IsStrictUnitImage s x g f ↔ HEq f ((CoGrothendieck.ι F[G,B] x.base).map
      (((s.fiberAction_V x.base ▸ (s.fiberAction x.base).ρ g).asHom).toFunctor.map
        (((F[G,B]).mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber))) := by
  rfl

/-- Transport a vertical strict unit image along an equality of its source. -/
private theorem strictUnitImage_transport {L : Type*} [Category* L]
    (I : (F[G,B]).CoGrothendieck ⥤ L) (V : Scheme.{u})
    (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base))
    {a a' : (F[G,B]).CoGrothendieck} (h : a' = a) (f : a ⟶ s.totalObj x g)
    (he : IsStrictUnitImage s x g f) (hi : IsIso f)
    (hl : (totalProj F[G,B]).IsHomLift (𝟙 V) f) {y : L} (t : I.obj (s.totalObj x g) ⟶ y)
    (l : I.obj a ⟶ y) (ht : I.map f ≫ t = l) (c : I.obj a' ⟶ y)
    (hc : c = I.map (eqToHom h) ≫ l) :
    ∃ f' : a' ⟶ s.totalObj x g, IsStrictUnitImage s x g f' ∧ IsIso f' ∧
      (totalProj F[G,B]).IsHomLift (𝟙 V) f' ∧ I.map f' ≫ t = c := by
  subst h
  refine ⟨f, he, hi, hl, ?_⟩
  rw [hc, ht, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]

/-- At each point of the action product the strict unit image is a vertical isomorphism that
intertwines the coherent and the strict translation. -/
theorem exists_strictUnitImage_comp
    (hc : ∀ (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base)),
      ∃ f : (⟨x.base, (B.map (singleObjSectionLabel (op x.base) g).toLoc).toFunctor.obj
          x.fiber⟩ : (F[G,B]).CoGrothendieck) ⟶ s.totalObj x g,
        IsIso f ∧ f.base = 𝟙 _ ∧ IsStrictUnitImage s x g f ∧
        (labelledTotalInclusion B (J G)).map f ≫ τ x g = labelArrow B g x.fiber)
    (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
      (StackOver.ofSlice F[G,B] hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    ∃ f : (CoGrothendieck.map (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) ⋙
          sliceExtensionTotalComparison F[G,B]).obj ⟨V, z⟩ ⟶
        (CoGrothendieck.map (sliceExtensionActionMorphism hG hS s) ⋙
          sliceExtensionTotalComparison F[G,B]).obj ⟨V, z⟩,
      IsStrictUnitImage s ((CoGrothendieck.map (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F[G,B] hG hS)) ⋙ sliceExtensionTotalComparison F[G,B]).obj ⟨V, z⟩)
        (sliceExtensionActionGroupPoint hG hS V z) f ∧ IsIso f ∧
      (totalProj F[G,B]).IsHomLift (𝟙 V) f ∧
      (labelledTotalInclusion B (J G)).map f ≫
        τ ((CoGrothendieck.map (groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice F[G,B] hG hS)) ⋙ sliceExtensionTotalComparison F[G,B]).obj ⟨V, z⟩)
          (sliceExtensionActionGroupPoint hG hS V z) =
        (coherentActionTranslation (B := B) hG hS).hom.app ⟨V, z⟩ := by
  obtain ⟨h, hh⟩ := coherentActionTranslation_app (B := B) hG hS V z
  obtain ⟨f, hi, hb, he, ht⟩ := hc ((Pt).obj ⟨V, z⟩) (sliceExtensionActionGroupPoint hG hS V z)
  have hlift : (totalProj F[G,B]).IsHomLift (𝟙 V) f := by
    refine IsHomLift.of_fac (totalProj F[G,B]) _ _ z.snd.2 z.snd.2 ?_
    change 𝟙 V = eqToHom z.snd.2.symm ≫ f.base.left ≫ eqToHom z.snd.2
    rw [hb, Over.id_left]
    exact ((congrArg (eqToHom z.snd.2.symm ≫ ·) (Category.id_comp (eqToHom z.snd.2))).trans
      (eqToHom_trans _ _)).symm
  exact strictUnitImage_transport s (I_B) V _ _ h f he hi hlift _ _ ht _ hh

end Translation

end HodgeAtoms
