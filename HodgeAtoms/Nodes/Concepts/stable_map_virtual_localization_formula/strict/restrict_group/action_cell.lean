module

public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.labels
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.components
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.points
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.translation
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points

/-!
# The action map of an action restricted along a homomorphism of groups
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
local notation "Trv[" T "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)
local notation "Lab[" ρ "]" =>
  (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor

variable {S : Scheme.{u}}

/-- A family of maps of group points takes equal points over equal objects to equal points. -/
private theorem heq_apply {G T : Grp (Over S)} (F : ∀ b : Over S, (yonedaGrp.obj G).obj (op b) →
      (yonedaGrp.obj T).obj (op b)) {b b' : Over S} (h : b = b') {g : (yonedaGrp.obj G).obj (op b)}
    {g' : (yonedaGrp.obj G).obj (op b')} (hg : HEq g g') : HEq (F b g) (F b' g') := by
  subst h
  obtain rfl := eq_of_heq hg
  exact HEq.rfl

/-- The action map of a coherent action is labelled by the group components of the points. -/
private theorem isLabelledBy_point {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    :
    IsLabelledBy (B := B) (coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
      (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
      (fun V z => sliceExtensionActionGroupPoint hGX hSX V z) :=
  ⟨coherentActionTranslation hGX hSX, coherentActionTranslation_app hGX hSX⟩

/-- The action map of a coherent action is labelled by the group components of the points, for maps
which are equal to the action map and to the projection. -/
private theorem isLabelledBy_action {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    {act pr : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (hact : act = coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
    (hpr : pr = groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
    (l : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal pr V z).base))
    (hl : ∀ V z, HEq (l V z) (sliceExtensionActionGroupPoint hGX hSX V z)) : IsLabelledBy act pr l := by
  subst hact hpr
  obtain rfl : l = fun V z => sliceExtensionActionGroupPoint hGX hSX V z :=
    funext fun V => funext fun z => eq_of_heq (hl V z)
  exact isLabelledBy_point hGX hSX

/-- The labels of the points of two action products agree along `ρ × 1`. -/
private theorem label_changeGroup {G T : Grp (Over S)} (ρ : G ⟶ T)
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    {f₁ : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (hf₁ : f₁ = groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX))
    {f₂ : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (hf₂ : f₂ = groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
    {q : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor}
    (hq : q = groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX))
    (l₁ : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal f₁ V z).base))
    (hl₁ : ∀ V z, HEq (l₁ V z) ((yonedaGrp.map ρ).app (op z.snd.1.base) (sliceExtensionActionGroupPoint hGX hSX V z)))
    (l₂ : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal f₂ V z).base))
    (hl₂ : ∀ V z, HEq (l₂ V z) (sliceExtensionActionGroupPoint hGX hSX V z)) :
    LabelsAgree q l₁ l₂ := by
  subst hf₁ hf₂ hq
  intro V z b β β' hβ hβ'
  rw [eq_of_heq (hl₁ V z), eq_of_heq (hl₂ V _)]
  exact sliceExtensionActionGroupPoint_changeGroup ρ ⟨_, hGX, hSX⟩ z β β' hβ hβ'

/-- The labels of a point and of its image under `1 × i` agree, after any homomorphism of groups. -/
private theorem label_productMap {G T : Grp (Over S)} (F : ∀ b : Over S, (yonedaGrp.obj G).obj (op b) →
      (yonedaGrp.obj T).obj (op b))
    {BY : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {BX : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BY).obj ⟨U⟩))
    (hSY : ((J T).toPseudofunctor.comp BY).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BX).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp BX).IsStack (Scheme.fppfTopology.over S))
    (i : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
    {g : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp BY)}
    (hg : g = groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY))
    {f : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp BX)}
    (hf : f = groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX))
    {j : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor}
    (hj : j = (groupSchemeActionProductMap G.X i).left)
    (k : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal g V z).base))
    (hk : ∀ V z, HEq (k V z) (F z.snd.1.base (sliceExtensionActionGroupPoint hGY hSY V z)))
    (l : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩), (yonedaGrp.obj T).obj (op (pointTotal f V z).base))
    (hl : ∀ V z, HEq (l V z) (F z.snd.1.base (sliceExtensionActionGroupPoint hGX hSX V z))) :
    SquareLabelsAgree j k l := by
  subst hg hf hj
  intro V z h
  refine (hl V _).trans (HEq.trans ?_ (hk V z).symm)
  exact heq_apply F h (sliceExtensionActionGroupPoint_productMap_heq (X := ⟨_, hGX, hSX⟩)
    (Y := ⟨_, hGY, hSY⟩) i z h)

/-- The comparison of the action maps along a homomorphism `ρ : G ⟶ T`, for actions given by
pseudofunctors with labels in `T`. -/
theorem exists_restrictGroup_actionCell {G T : Grp (Over S)} (ρ : G ⟶ T)
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {BY : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BY).obj ⟨U⟩))
    (hSY : ((J T).toPseudofunctor.comp BY).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (hB : BY = Trv[T,K]) (α : BY ⟶ B)
    (f : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
    {i : sliceExtension ((J T).toPseudofunctor.comp BY) ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    (e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp B)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY)).obj z).base)
        (e.hom.app z))
    (AY : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp BY))
    (hAY : AY.action = (Lab[ρ]).comp BY)
    (AX : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp B))
    (hAX : AX.action = (Lab[ρ]).comp B)
    {b₁ : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp BY)}
    (hb₁ : b₁ = coherentActionSliceMorphism hGY hSY AY)
    {a₁ : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (ha₁ : a₁ = coherentActionSliceMorphism hGX hSX AX)
    {b₂ : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp BY)}
    (hb₂ : b₂ = coherentActionSliceMorphism hGY hSY ⟨_, rfl⟩)
    {a₂ : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (ha₂ : a₂ = coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
    {g₁ : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp BY)}
    (hg₁ : g₁ = groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY))
    {f₁ : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (hf₁ : f₁ = groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX))
    {g₂ : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp BY)}
    (hg₂ : g₂ = groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGY hSY))
    {f₂ : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (hf₂ : f₂ = groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
    {p : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor}
    (hp' : p = groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGY hSY))
    {q : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor}
    (hq' : q = groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX))
    {j₁ : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor}
    (hj₁ : j₁ = (groupSchemeActionProductMap G.X f).left)
    {j₂ : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor}
    (hj₂ : j₂ = (groupSchemeActionProductMap T.X f).left)
    (k₁ : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal g₁ V z).base))
    (hk₁ : ∀ V z, HEq (k₁ V z) ((yonedaGrp.map ρ).app (op z.snd.1.base) (sliceExtensionActionGroupPoint hGY hSY V z)))
    (k₂ : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal g₂ V z).base))
    (hk₂ : ∀ V z, HEq (k₂ V z) (sliceExtensionActionGroupPoint hGY hSY V z))
    (l₁ : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal f₁ V z).base))
    (hl₁ : ∀ V z, HEq (l₁ V z) ((yonedaGrp.map ρ).app (op z.snd.1.base) (sliceExtensionActionGroupPoint hGX hSX V z)))
    (l₂ : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal f₂ V z).base))
    (hl₂ : ∀ V z, HEq (l₂ V z) (sliceExtensionActionGroupPoint hGX hSX V z))
    (H₁ : g₁ ≫ i = j₁ ≫ f₁) (H₂ : g₂ ≫ i = j₂ ≫ f₂) (hp : g₁ = p ≫ g₂) (hq : f₁ = q ≫ f₂)
    (c₁ : g₁ ≅ b₁) (hc₁ : IsUnitCell c₁) (c₂ : g₂ ≅ b₂) (hc₂ : IsUnitCell c₂)
    (cell₁ : b₁ ≫ i ≅ j₁ ≫ a₁) (h₁ : ∀ V z, CellComponentsAt α e b₁ g₁ cell₁ V z (k₁ V z))
    (cell₂ : b₂ ≫ i ≅ j₂ ≫ a₂) (h₂ : ∀ V z, CellComponentsAt α e b₂ g₂ cell₂ V z (k₂ V z))
    (c : p ≫ j₂ ≅ j₁ ≫ q) (hc : ProjectionCellsAgree H₁ H₂ hp hq c) :
    ∃ w : a₁ ≅ q ≫ a₂, FixingCellsAgree hp c₁ c₂ cell₁ cell₂ c w :=
  exists_comparisonCell_of_isLabelledBy hB α e vertical k₁ k₂ l₁ l₂
    (exists_restrictedTranslation ρ hGY hSY AY hAY hb₁ hg₁ k₁ hk₁)
    (isLabelledBy_action hGY hSY hb₂ hg₂ k₂ hk₂)
    (exists_restrictedTranslation ρ hGX hSX AX hAX ha₁ hf₁ l₁ hl₁)
    (isLabelledBy_action hGX hSX ha₂ hf₂ l₂ hl₂) H₁ H₂
    (label_productMap (fun b => (yonedaGrp.map ρ).app (op b)) hGY hSY hGX hSX f hg₁ hf₁ hj₁ k₁ hk₁
      l₁ hl₁)
    (label_productMap (fun _ g => g) hGY hSY hGX hSX f hg₂ hf₂ hj₂ k₂ hk₂ l₂ hl₂) hp hq
    (label_changeGroup ρ hGY hSY hg₁ hg₂ hp' k₁ hk₁ k₂ hk₂)
    (label_changeGroup ρ hGX hSX hf₁ hf₂ hq' l₁ hl₁ l₂ hl₂) c₁ hc₁ c₂ hc₂ cell₁ h₁ cell₂ h₂ c hc

end HodgeAtoms
