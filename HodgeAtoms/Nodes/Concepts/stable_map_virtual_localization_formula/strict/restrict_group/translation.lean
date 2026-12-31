module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_total
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.forget.api

/-!
# The translation of an action restricted along a homomorphism of groups
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Lab[" ρ "]" =>
  (CategoryTheory.Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor

variable {S : Scheme.{u}}

/-- The image of an equality of objects followed by an arrow. -/
private theorem heq_map_eqToHom_comp {A₁ A₂ : Type*} [Category* A₁] [Category* A₂] (F : A₁ ⥤ A₂)
    {a b : A₁} (h : a = b) {c : A₂} (m : F.obj b ⟶ c) : HEq (F.map (eqToHom h) ≫ m) m := by
  subst h
  rw [eqToHom_refl, F.map_id, Category.id_comp]

/-- The same after a further functor. -/
private theorem heq_map_map_eqToHom_comp {A₁ A₂ A₃ : Type*} [Category* A₁] [Category* A₂]
    [Category* A₃] (F : A₁ ⥤ A₂) (Φ : A₂ ⥤ A₃) {a b : A₁} (h : a = b) {c : A₂} (m : F.obj b ⟶ c) :
    HEq (Φ.map (F.map (eqToHom h) ≫ m)) (Φ.map m) := by
  subst h
  rw [eqToHom_refl, F.map_id, Category.id_comp]

/-- The translation of a coherent action on `Z`, read after a functor `I` which is a functor `Φ` of
the total category with labels in `G`. -/
private theorem exists_translation_of_heq {G : Grp (Over S)}
    {B' : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hZ : (J G).toPseudofunctor.comp B' = Z) (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    (hS : Z.IsStack (Scheme.fppfTopology.over S)) {E : Type*} [Category* E]
    (I : Z.CoGrothendieck ⥤ E) (Φ : LabelledTotal B' ⥤ E)
    (hI : HEq I (labelledTotalInclusion B' (J G) ⋙ Φ)) :
    ∃ t : totalAfter I (coherentActionSliceMorphism hG hS ⟨B', hZ⟩) ≅
        totalAfter I (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice Z hG hS)),
      ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
          (StackOver.ofSlice Z hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩)
        (y : B'.obj ⟨(J G).obj (op z.snd.1.base)⟩), HEq y z.snd.1.fiber →
        (∃ y₁ : Z.obj ⟨op z.snd.1.base⟩,
          HEq y₁ ((B'.map (singleObjSectionLabel (op z.snd.1.base)
            (sliceExtensionActionGroupPoint hG hS V z)).toLoc).toFunctor.obj y) ∧
          (CoGrothendieck.map (coherentActionSliceMorphism hG hS ⟨B', hZ⟩) ⋙
            sliceExtensionTotalComparison Z).obj ⟨V, z⟩ = ⟨z.snd.1.base, y₁⟩) ∧
        HEq (t.hom.app ⟨V, z⟩)
          (Φ.map (labelArrow B' (sliceExtensionActionGroupPoint hG hS V z) y)) := by
  subst hZ
  obtain rfl := eq_of_heq hI
  refine ⟨Functor.isoWhiskerRight (coherentActionTranslation hG hS) Φ, fun V z y hy => ?_⟩
  obtain rfl := eq_of_heq hy
  obtain ⟨h, h'⟩ := coherentActionTranslation_app hG hS V z
  refine ⟨⟨_, HEq.rfl, h⟩, ?_⟩
  exact (heq_of_eq (congrArg Φ.map h')).trans (heq_map_map_eqToHom_comp _ Φ h _)

/-- The translation of an action of `G` on `Z` whose pseudofunctor is the restriction of `B` along
`ρ : G ⟶ T`, read in the total category with labels in `T`. -/
private theorem exists_relabelled_translation {G T : Grp (Over S)} (ρ : G ⟶ T)
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hT : (J T).toPseudofunctor.comp B = Z) (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    (hS : Z.IsStack (Scheme.fppfTopology.over S)) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) Z)
    (hA : A.action = (Lab[ρ]).comp B) (I : Z.CoGrothendieck ⥤ LabelledTotal B)
    (hI : HEq I (labelledTotalInclusion B (J T))) :
    ∃ t : totalAfter I (coherentActionSliceMorphism hG hS A) ≅
        totalAfter I (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice Z hG hS)),
      ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
          (StackOver.ofSlice Z hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩)
        (m : (yonedaGrp.obj T).obj (op z.snd.1.base)),
        m = (yonedaGrp.map ρ).app (op z.snd.1.base) (sliceExtensionActionGroupPoint hG hS V z) →
        ∀ y : B.obj ⟨(J T).obj (op z.snd.1.base)⟩, HEq y z.snd.1.fiber →
        (∃ y₁ : Z.obj ⟨op z.snd.1.base⟩,
          HEq y₁ ((B.map (singleObjSectionLabel (op z.snd.1.base) m).toLoc).toFunctor.obj y) ∧
          (CoGrothendieck.map (coherentActionSliceMorphism hG hS A) ⋙
            sliceExtensionTotalComparison Z).obj ⟨V, z⟩ = ⟨z.snd.1.base, y₁⟩) ∧
        HEq (t.hom.app ⟨V, z⟩) (labelArrow B m y) := by
  obtain ⟨A₀, hA₀⟩ := A
  subst hA
  have hI' : HEq I (labelledTotalInclusion ((Lab[ρ]).comp B) (J G) ⋙
      labelledTotalForget (CategoryTheory.Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) B) :=
    hI.trans (labelledTotalInclusion_relabel_heq (yonedaGrp.map ρ) B (hT.trans hA₀.symm))
  refine (exists_translation_of_heq hA₀ hG hS I _ hI').imp fun t ht V z m hm y hy => ?_
  have hH := ht V z y hy
  refine ⟨hH.1.imp fun y₁ hy₁ => ⟨hy₁.1.trans ?_, hy₁.2⟩, hH.2.trans ?_⟩
  · rw [hm]
    exact labelledTotalForget_labelArrow_heq (yonedaGrp.map ρ) B
      (sliceExtensionActionGroupPoint hG hS V z) y
  · rw [hm]
    exact heq_of_eq (congrArg (fun θ => (B.map (Quiver.Hom.toLoc θ)).toFunctor.obj y)
      (relabel_singleObjSectionLabel (yonedaGrp.map ρ) (sliceExtensionActionGroupPoint hG hS V z)))

/-- A label arrow after an equality of objects. -/
private theorem exists_eqToHom_labelArrow {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} {b : Over S} (m : (yonedaGrp.obj T).obj (op b))
    (y : B.obj ⟨(J T).obj (op b)⟩) {w : ((J T).toPseudofunctor.comp B).CoGrothendieck}
    (hw : ∃ y₁ : ((J T).toPseudofunctor.comp B).obj ⟨op b⟩,
      HEq y₁ ((B.map (singleObjSectionLabel (op b) m).toLoc).toFunctor.obj y) ∧ w = ⟨b, y₁⟩)
    (f : (labelledTotalInclusion B (J T)).obj w ⟶ (labelledTotalInclusion B (J T)).obj ⟨b, y⟩)
    (hf : HEq f (labelArrow B m y)) :
    ∃ h : w = ⟨b, (B.map (singleObjSectionLabel (op b) m).toLoc).toFunctor.obj y⟩,
      f = (labelledTotalInclusion B (J T)).map (eqToHom h) ≫ labelArrow B m y := by
  obtain ⟨y₁, hy₁, rfl⟩ := hw
  obtain rfl := eq_of_heq hy₁
  exact ⟨rfl, eq_of_heq (hf.trans (heq_map_eqToHom_comp (labelledTotalInclusion B (J T)) rfl _).symm)⟩

/-- Restrict a coherent action of `T`, given by `B`, along `ρ : G ⟶ T`. In the total category with
labels in `T`, the translation of the restricted action at `(g, x)` is the arrow with label `ρ(g)`
from the translate of `x` to `x`. -/
theorem exists_restrictedTranslation {G T : Grp (Over S)} (ρ : G ⟶ T)
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp B))
    (hA : A.action = (Lab[ρ]).comp B)
    {act pr : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (hact : act = coherentActionSliceMorphism hG hS A)
    (hpr : pr = groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hG hS))
    (l : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩),
        (yonedaGrp.obj T).obj (op (pointTotal pr V z).base))
    (hl : ∀ V z, HEq (l V z)
      ((yonedaGrp.map ρ).app (op z.snd.1.base) (sliceExtensionActionGroupPoint hG hS V z))) :
    ∃ t : totalAfter (labelledTotalInclusion B (J T)) act ≅
        totalAfter (labelledTotalInclusion B (J T)) pr,
      ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
          (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩),
        ∃ h : pointTotal act V z = ⟨(pointTotal pr V z).base,
            (B.map (singleObjSectionLabel (op _) (l V z)).toLoc).toFunctor.obj
              (pointTotal pr V z).fiber⟩,
          t.hom.app ⟨V, z⟩ = (labelledTotalInclusion B (J T)).map (eqToHom h) ≫
            labelArrow B (l V z) (pointTotal pr V z).fiber := by
  subst hact hpr
  exact (exists_relabelled_translation ρ rfl hG hS A hA _ HEq.rfl).imp fun t ht V z =>
    have h := ht V z (l V z) (eq_of_heq (hl V z)) z.snd.1.fiber HEq.rfl
    exists_eqToHom_labelArrow (l V z) z.snd.1.fiber h.1 _ h.2

end HodgeAtoms
