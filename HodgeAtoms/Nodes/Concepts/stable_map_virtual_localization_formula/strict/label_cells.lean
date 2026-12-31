module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.formula
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_laws
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_points
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.label_cells_core
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.triple
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_group_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells.api

/-!
# Coherent cells for a strict action on the restriction of a labelled stack

The strict action is compared with the coherent one by its labelled translations. When these satisfy
the unit and the multiplication law, every equivariant map from a stack with trivial action has
coherent cells along every change of groups.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Trv[" T "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)

variable {S : Scheme.{u}} {G T : Grp (Over S)}

/-- Let a strict action of `T` be related to a coherent action by labelled arrows that are natural,
restrict to the strict unit images, and satisfy the unit and multiplication laws. Then there is a
strict-to-coherent comparison such that every equivariant map from a stack with trivial action has
coherent cells along every homomorphism `ρ : G ⟶ T`. -/
theorem exists_strictComparison_cells
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B))
    (τ : ∀ (x : ((J T).toPseudofunctor.comp B).CoGrothendieck)
      (g : (yonedaGrp.obj T).obj (op x.base)),
      (labelledTotalInclusion B (J T)).obj (s.totalObj x g) ⟶ (labelledTotalInclusion B (J T)).obj x)
    (hn : ∀ {x y : ((J T).toPseudofunctor.comp B).CoGrothendieck} (f : x ⟶ y)
      {g : (yonedaGrp.obj T).obj (op x.base)} {k : (yonedaGrp.obj T).obj (op y.base)}
      (hg : (yonedaGrp.obj T).map f.base.op k = g),
      (labelledTotalInclusion B (J T)).map (s.totalMap f hg) ≫ τ y k =
        τ x g ≫ (labelledTotalInclusion B (J T)).map f)
    (hc : ∀ (x : ((J T).toPseudofunctor.comp B).CoGrothendieck)
      (g : (yonedaGrp.obj T).obj (op x.base)),
      ∃ f : (⟨x.base, (B.map (singleObjSectionLabel (op x.base) g).toLoc).toFunctor.obj
          x.fiber⟩ : ((J T).toPseudofunctor.comp B).CoGrothendieck) ⟶ s.totalObj x g,
        IsIso f ∧ f.base = 𝟙 _ ∧ IsStrictUnitImage s x g f ∧
        (labelledTotalInclusion B (J T)).map f ≫ τ x g = labelArrow B g x.fiber)
    (h1 : ∀ (x : ((J T).toPseudofunctor.comp B).CoGrothendieck) (h : s.totalObj x 1 = x),
      τ x 1 = (labelledTotalInclusion B (J T)).map (eqToHom h))
    (hm : ∀ (x : ((J T).toPseudofunctor.comp B).CoGrothendieck)
      (g k : (yonedaGrp.obj T).obj (op x.base))
      (h : s.totalObj (s.totalObj x k) g = s.totalObj x (g * k)),
      τ (s.totalObj x k) g ≫ τ x k = (labelledTotalInclusion B (J T)).map (eqToHom h) ≫ τ x (g * k)) :
    ∃ θ : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X,
        (StackOver.ofSlice _ hGX hSX).X;
        (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩).left,
        (sliceExtensionDmStackGroupAction hGX hSX s).smul),
      IsStrictCoherentActionComparison (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩ s
        (sliceExtensionDmStackGroupAction hGX hSX s).smul θ ∧
      ∀ (G : Grp (Over S)) (ρ : G.X ⟶ T.X) (_ : IsMonHom ρ) (F : FppfSliceStack S)
        (α : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ B),
        HasChangeGroupCells ρ
          (coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) F.val)
            ⟨_, hGX, hSX⟩ ⟨B, rfl⟩ α)
          (sliceExtensionDmStackGroupAction hGX hSX s)
          (coherentFixingCell T F ⟨_, hGX, hSX⟩ ⟨B, rfl⟩ α) θ := by
  obtain ⟨θ₀, b, hθ₀, hb, he⟩ := exists_strictTranslation hGX hSX s τ hn hc
  have hl := coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩
  obtain ⟨θ, hθ, h⟩ := strictComparison_of_unitImage hGX hSX s hl θ₀ hθ₀
  refine ⟨θ, (IsStrictCoherentActionComparison_def (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩ s
    (sliceExtensionActionMorphism hGX hSX s) θ).mpr h, fun G ρ hρ F α => ?_⟩
  let N : StrictTranslationComparison s (coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
      (sliceExtensionActionMorphism hGX hSX s)
      (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
      (sliceExtensionActionGroupPoint hGX hSX) (coherentActionTranslation hGX hSX) :=
    ⟨τ, h1, hm, b, fun V z => hb ⟨V, z⟩, θ₀, he⟩
  exact hasChangeGroupCells_of_components ρ hGX hSX N θ hθ F.val F.property.1 F.property.2 (trivialCoherentAction (yonedaGrp.obj T) F.val) F.val rfl
    α _ (coherentActionUnderlyingMapComparison T F (trivialCoherentAction (yonedaGrp.obj T) F.val)
      ⟨_, hGX, hSX⟩ ⟨B, rfl⟩ α)
    (coherentActionUnderlyingMapComparison_vertical T F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) ⟨_, hGX, hSX⟩ ⟨B, rfl⟩ α)
    (trivialCoherentActionUnitCell T F) (trivialCoherentActionUnitCell_spec T F) _
    (coherentActionMorphismCell_components (trivialCoherentAction (yonedaGrp.obj T) F.val)
      (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩ α _ _ _)

end HodgeAtoms
