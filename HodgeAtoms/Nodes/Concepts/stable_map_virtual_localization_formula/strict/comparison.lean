module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.from_labelled.api
public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.translated
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.translation
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_total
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

universe w w' v₁ u₁

/-- A family of vertical comparisons that intertwines a natural isomorphism with a natural family of
arrows, after a faithful functor, gives a two-cell, and the family is a natural isomorphism. -/
theorem isoOfTranslatedFamily
    {C : Type u₁} [Category.{v₁} C] {S : C}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {E : Type*} [Category* E] (I : Z.CoGrothendieck ⥤ E) [I.Faithful]
    (α β π : X ⟶ sliceExtension Z)
    (a : totalAfter I α ≅ totalAfter I π)
    (t : ∀ z, I.obj ((CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z).obj z) ⟶
      I.obj ((CoGrothendieck.map π ⋙ sliceExtensionTotalComparison Z).obj z))
    (ht : ∀ {z z' : X.CoGrothendieck} (f : z ⟶ z'),
      I.map ((CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z).map f) ≫ t z' =
        t z ≫ I.map ((CoGrothendieck.map π ⋙ sliceExtensionTotalComparison Z).map f))
    (R : ∀ x : X.CoGrothendieck, ((CoGrothendieck.map α ⋙ sliceExtensionTotalComparison Z).obj x ⟶
        (CoGrothendieck.map β ⋙ sliceExtensionTotalComparison Z).obj x) → Prop)
    (h : ∀ x, ∃ f, R x f ∧ IsIso f ∧ (totalProj Z).IsHomLift (𝟙 x.base) f ∧
      I.map f ≫ t x = a.hom.app x) :
    ∃ (θ : α ≅ β) (b : totalAfter I β ≅ totalAfter I π),
      (∀ (V : C) (z : X.obj ⟨op V⟩), R ⟨V, z⟩ ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z).1) ∧
      (∀ z, b.hom.app z = t z) ∧
      ∀ (V : C) (z : X.obj ⟨op V⟩), cellTotal I θ V z ≫ b.hom.app ⟨V, z⟩ = a.hom.app ⟨V, z⟩ := by
  have hi : ∀ z, IsIso (t z) := fun z => by
    obtain ⟨f, -, hf, -, he⟩ := h z
    exact IsIso.of_isIso_fac_left he
  let b : totalAfter I β ≅ totalAfter I π :=
    NatIso.ofComponents (fun z => @asIso _ _ _ _ (t z) (hi z)) (fun f => ht f)
  obtain ⟨θ, hθ⟩ := isoOfTranslatedComponents I α β a b.hom
    (fun z f => R z f ∧ I.map f ≫ t z = a.hom.app z) (fun x => by
      obtain ⟨f, h₁, h₂, h₃, h₄⟩ := h x
      exact ⟨f, ⟨h₁, h₄⟩, h₂, h₃, h₄⟩)
  exact ⟨θ, b, fun V z => (hθ V z).1, fun z => rfl, fun V z => (hθ V z).2⟩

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


/-- An arrow that is the labelled arrow from the strict translate of `x` by `g` to `x`. -/
def IsStrictTranslate (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base))
    {a : (F[G,B]).CoGrothendieck} (k : (I_B).obj a ⟶ (I_B).obj x) : Prop :=
  HEq k (τ x g)

/-- Being the labelled arrow of a strict translate is the stated equality of arrows. -/
theorem isStrictTranslate_iff (x : (F[G,B]).CoGrothendieck)
    (g : (yonedaGrp.obj G).obj (op x.base))
    {a : (F[G,B]).CoGrothendieck} (k : (I_B).obj a ⟶ (I_B).obj x) :
    IsStrictTranslate s τ x g k ↔ HEq k (τ x g) := by
  rfl

/-- The labelled arrow of a strict translate, moved along an equality of its source. -/
private theorem isStrictTranslate_transport {x a : (F[G,B]).CoGrothendieck}
    {g : (yonedaGrp.obj G).obj (op x.base)} (h : a = s.totalObj x g) :
    IsStrictTranslate s τ x g ((I_B).map (eqToHom h) ≫ τ x g) := by
  subst h
  refine (isStrictTranslate_iff s τ _ _ _).mpr (heq_of_eq ?_)
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Naturality of the labelled arrows of the strict translates, moved along equalities. -/
private theorem strictTranslate_natural_transport
    (hn : ∀ {x y : (F[G,B]).CoGrothendieck} (f : x ⟶ y)
      {g : (yonedaGrp.obj G).obj (op x.base)} {k : (yonedaGrp.obj G).obj (op y.base)}
      (hg : (yonedaGrp.obj G).map f.base.op k = g),
      (labelledTotalInclusion B (J G)).map (s.totalMap f hg) ≫ τ y k =
        τ x g ≫ (labelledTotalInclusion B (J G)).map f)
    {x y a a' : (F[G,B]).CoGrothendieck} (f : x ⟶ y)
    {g : (yonedaGrp.obj G).obj (op x.base)} {k : (yonedaGrp.obj G).obj (op y.base)}
    (hg : (yonedaGrp.obj G).map f.base.op k = g) (ha : a = s.totalObj x g)
    (ha' : a' = s.totalObj y k) (φ : a ⟶ a') (h : HEq φ (s.totalMap f hg)) :
    (I_B).map φ ≫ (I_B).map (eqToHom ha') ≫ τ y k =
      ((I_B).map (eqToHom ha) ≫ τ x g) ≫ (I_B).map f := by
  subst ha ha'
  rw [eq_of_heq h, eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  exact hn f hg

/-- Let `act` be the strict translate of `pr` by the group points `gp`. If the strict unit images
intertwine the labelled arrows of the strict translates with a natural isomorphism `t₀` from the
labelled total functor of `act₀` to that of `pr`, then they form a two-cell from `act₀` to `act`,
and the labelled arrows form a natural isomorphism. -/
theorem exists_translatedCell
    (hn : ∀ {x y : (F[G,B]).CoGrothendieck} (f : x ⟶ y)
      {g : (yonedaGrp.obj G).obj (op x.base)} {k : (yonedaGrp.obj G).obj (op y.base)}
      (hg : (yonedaGrp.obj G).map f.base.op k = g),
      (labelledTotalInclusion B (J G)).map (s.totalMap f hg) ≫ τ y k =
        τ x g ≫ (labelledTotalInclusion B (J G)).map f)
    {W : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {act₀ act pr : W ⟶ sliceExtension F[G,B]}
    (t₀ : totalAfter I_B act₀ ≅ totalAfter I_B pr)
    (gp : ∀ z : W.CoGrothendieck, (yonedaGrp.obj G).obj
      (op ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).obj z).base))
    (hact : ∀ z, (CoGrothendieck.map act ⋙ sliceExtensionTotalComparison F[G,B]).obj z =
      s.totalObj ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).obj z) (gp z))
    (hmap : ∀ {z z' : W.CoGrothendieck} (f : z ⟶ z'), ∃ hg : (yonedaGrp.obj G).map
        ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).map f).base.op (gp z') =
          gp z,
      HEq ((CoGrothendieck.map act ⋙ sliceExtensionTotalComparison F[G,B]).map f)
        (s.totalMap ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).map f) hg))
    (hU : ∀ z, ∃ (f : (CoGrothendieck.map act₀ ⋙ sliceExtensionTotalComparison F[G,B]).obj z ⟶
          (CoGrothendieck.map act ⋙ sliceExtensionTotalComparison F[G,B]).obj z)
        (k : (I_B).obj ((CoGrothendieck.map act ⋙ sliceExtensionTotalComparison F[G,B]).obj z) ⟶
          (I_B).obj ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).obj z)),
      IsStrictUnitImage s ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).obj z)
          (gp z) f ∧ IsIso f ∧ (totalProj F[G,B]).IsHomLift (𝟙 z.base) f ∧
        IsStrictTranslate s τ
          ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).obj z) (gp z) k ∧
        (I_B).map f ≫ k = t₀.hom.app z) :
    ∃ (θ : act₀ ≅ act) (b : totalAfter I_B act ≅ totalAfter I_B pr),
      (∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), IsStrictUnitImage s
        ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).obj ⟨V, z⟩) (gp ⟨V, z⟩)
          ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z).1) ∧
      (∀ z, IsStrictTranslate s τ
        ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).obj z) (gp z)
          (a := (CoGrothendieck.map act ⋙ sliceExtensionTotalComparison F[G,B]).obj z)
          (b.hom.app z)) ∧
      ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
        cellTotal I_B θ V z ≫ b.hom.app ⟨V, z⟩ = t₀.hom.app ⟨V, z⟩ := by
  obtain ⟨θ, b, h₁, h₂, h₃⟩ := isoOfTranslatedFamily I_B act₀ act pr t₀
    (fun z => (I_B).map (eqToHom (hact z)) ≫ τ _ (gp z))
    (fun f => by
      obtain ⟨hg, he⟩ := hmap f
      exact strictTranslate_natural_transport s τ hn _ hg (hact _) (hact _) _ he)
    (fun z f => IsStrictUnitImage s
      ((CoGrothendieck.map pr ⋙ sliceExtensionTotalComparison F[G,B]).obj z) (gp z) f)
    (fun z => by
      obtain ⟨f, k, hf, hi, hl, hk, he⟩ := hU z
      refine ⟨f, hf, hi, hl, (congrArg (fun k => _ ≫ k) (eq_of_heq ?_)).trans he⟩
      exact ((isStrictTranslate_iff s τ _ _ _).mp (isStrictTranslate_transport s τ (hact z))).trans
        ((isStrictTranslate_iff s τ _ _ _).mp hk).symm)
  refine ⟨θ, b, h₁, fun z => ?_, h₃⟩
  rw [h₂ z]
  exact isStrictTranslate_transport s τ (hact z)

/-- The strict and the coherent action morphism are related by a two-cell given by the strict unit
images, and the labelled arrows of the strict translates form a natural isomorphism that
intertwines it with the coherent translation. -/
theorem exists_strictTranslation
    (hn : ∀ {x y : (F[G,B]).CoGrothendieck} (f : x ⟶ y)
      {g : (yonedaGrp.obj G).obj (op x.base)} {k : (yonedaGrp.obj G).obj (op y.base)}
      (hg : (yonedaGrp.obj G).map f.base.op k = g),
      (labelledTotalInclusion B (J G)).map (s.totalMap f hg) ≫ τ y k =
        τ x g ≫ (labelledTotalInclusion B (J G)).map f)
    (hc : ∀ (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base)),
      ∃ f : (⟨x.base, (B.map (singleObjSectionLabel (op x.base) g).toLoc).toFunctor.obj
          x.fiber⟩ : (F[G,B]).CoGrothendieck) ⟶ s.totalObj x g,
        IsIso f ∧ f.base = 𝟙 _ ∧ IsStrictUnitImage s x g f ∧
        (labelledTotalInclusion B (J G)).map f ≫ τ x g = labelArrow B g x.fiber) :
    ∃ (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct G.X (StackOver.ofSlice F[G,B] hG hS)).X.toSchPseudofunctor)
          (G := (StackOver.ofSlice F[G,B] hG hS).X.toSchPseudofunctor))
        (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) (sliceExtensionActionMorphism hG hS s))
      (b : (Mv) ⋙ I_B ≅ (Pt) ⋙ I_B),
      (∀ (V : Scheme.{u}) z, IsStrictUnitImage s ((Pt).obj ⟨V, z⟩)
        (sliceExtensionActionGroupPoint hG hS V z) ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z).1) ∧
      (∀ z, IsStrictTranslate s τ ((Pt).obj z)
        (sliceExtensionActionGroupPoint hG hS z.base z.fiber) (b.hom.app z)) ∧
      ∀ (V : Scheme.{u}) z, (I_B).map ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z).1 ≫
          b.hom.app ⟨V, z⟩ = (coherentActionTranslation (B := B) hG hS).hom.app ⟨V, z⟩ := by
  refine exists_translatedCell s τ hn
    (act₀ := coherentActionSliceMorphism hG hS ⟨B, rfl⟩) (act := sliceExtensionActionMorphism hG hS s)
    (pr := groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F[G,B] hG hS))
    (coherentActionTranslation (B := B) hG hS)
    (fun z => sliceExtensionActionGroupPoint hG hS z.base z.fiber) (fun z => rfl) ?_ ?_
  · intro z z' f
    obtain ⟨hg, he⟩ := sliceExtensionActionMorphism_totalComparison_map hG hS s f
    exact ⟨hg, heq_of_eq he⟩
  · intro z
    obtain ⟨f, hf, hi, hl, he⟩ := exists_strictUnitImage_comp hG hS s τ hc z.base z.fiber
    exact ⟨f, _, hf, hi, hl, (isStrictTranslate_iff s τ _ _ _).mpr HEq.rfl, he⟩

/-- A two-cell whose components are the strict unit images is the comparison of the strict with the
coherent action. -/
theorem strictComparison_of_unitImage
    {aC : StackInGroupoids.Hom (groupSchemeActionProduct G.X
      (StackOver.ofSlice F[G,B] hG hS)).X (StackOver.ofSlice F[G,B] hG hS).X}
    (h : aC = coherentActionSliceMorphism hG hS ⟨B, rfl⟩)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct G.X (StackOver.ofSlice F[G,B] hG hS)).X.toSchPseudofunctor)
          (G := (StackOver.ofSlice F[G,B] hG hS).X.toSchPseudofunctor))
        (coherentActionSliceMorphism hG hS ⟨B, rfl⟩) (sliceExtensionActionMorphism hG hS s))
    (hθ : ∀ (V : Scheme.{u}) z, IsStrictUnitImage s ((Pt).obj ⟨V, z⟩)
        (sliceExtensionActionGroupPoint hG hS V z) ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z).1) :
    ∃ θ' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct G.X (StackOver.ofSlice F[G,B] hG hS)).X.toSchPseudofunctor)
          (G := (StackOver.ofSlice F[G,B] hG hS).X.toSchPseudofunctor))
        aC (sliceExtensionActionMorphism hG hS s),
      HEq θ' θ ∧
      ∀ (V : Scheme.{u}) z, HEq ((sliceExtensionTotalComparison F[G,B]).map
          ((CoGrothendieck.ι (StackOver.ofSlice F[G,B] hG hS).X.toSchPseudofunctor V).map
            ((θ'.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F[G,B] ((Pt).obj ⟨V, z⟩).base).map
          (((s.fiberAction_V ((Pt).obj ⟨V, z⟩).base ▸
              (s.fiberAction ((Pt).obj ⟨V, z⟩).base).ρ
                (sliceExtensionActionGroupPoint hG hS V z)).asHom).toFunctor.map
            (((F[G,B]).mapId ⟨op ((Pt).obj ⟨V, z⟩).base⟩).hom.toNatTrans.app
              ((Pt).obj ⟨V, z⟩).fiber))) := by
  subst h
  exact ⟨θ, HEq.rfl, fun V z => (heq_of_eq (sliceExtensionTotalComparison_map_vertical F[G,B]
    ((θ.hom.as.app ⟨op V⟩).toNatTrans.app z))).trans
      ((isStrictUnitImage_iff s _ _ _).mp (hθ V z))⟩

/-- Compare strict and coherent actions by their natural translations. -/
theorem strictComparisonOfTranslation
    (hn : ∀ {x y : (F[G,B]).CoGrothendieck} (f : x ⟶ y)
      {g : (yonedaGrp.obj G).obj (op x.base)} {k : (yonedaGrp.obj G).obj (op y.base)}
      (hg : (yonedaGrp.obj G).map f.base.op k = g),
      (labelledTotalInclusion B (J G)).map (s.totalMap f hg) ≫ τ y k =
        τ x g ≫ (labelledTotalInclusion B (J G)).map f)
    (hc : ∀ (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base)),
      ∃ f : (⟨x.base, (B.map (singleObjSectionLabel (op x.base) g).toLoc).toFunctor.obj
          x.fiber⟩ : (F[G,B]).CoGrothendieck) ⟶ s.totalObj x g,
        IsIso f ∧ f.base = 𝟙 _ ∧ IsStrictUnitImage s x g f ∧
        (labelledTotalInclusion B (J G)).map f ≫ τ x g = labelArrow B g x.fiber) :
    ∃ θ, IsStrictCoherentActionComparison (X := ⟨F[G,B], hG, hS⟩)
      ⟨B, rfl⟩ s (sliceExtensionActionMorphism hG hS s) θ := by
  obtain ⟨θ, b, hθ, -, -⟩ := exists_strictTranslation hG hS s τ hn hc
  obtain ⟨θ', -, h⟩ := strictComparison_of_unitImage hG hS s
    (coherentActionMorphism_left (X := ⟨_, hG, hS⟩) ⟨B, rfl⟩) θ hθ
  exact ⟨θ', (IsStrictCoherentActionComparison_def (X := ⟨F[G,B], hG, hS⟩) ⟨B, rfl⟩ s
    (sliceExtensionActionMorphism hG hS s) θ').mpr h⟩

end Translation

end HodgeAtoms
