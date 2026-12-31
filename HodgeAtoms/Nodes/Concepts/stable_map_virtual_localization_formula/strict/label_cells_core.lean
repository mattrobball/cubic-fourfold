module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.formula
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.comparison_data
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_action_cells
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api

/-!
# The coherent cells of a map to a stack with compared actions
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

/-- Let the action of `T` on `B` be compared with a strict action through labelled translations. A map
from a stack whose action has the trivial labels has coherent cells along the change of groups, for
the unit cell of the trivial action followed by an equivariance cell with coherent components. -/
theorem hasChangeGroupCells_of_components (ρ : G.X ⟶ T.X) [IsMonHom ρ]
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)}
    (N : StrictTranslationComparison s (coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
      (sliceExtensionActionMorphism hGX hSX s)
      (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
      (sliceExtensionActionGroupPoint hGX hSX) (coherentActionTranslation hGX hSX))
    (θ : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩).left,
      (sliceExtensionDmStackGroupAction hGX hSX s).smul))
    (hθ : HEq θ N.cell)
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hSF : F.IsStack (Scheme.fppfTopology.over S))
    (B₀ : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (_ : B₀.action = Trv[T,K])
    (α : B₀.action ⟶ B)
    (i : StackOver.Hom (StackOver.ofSlice F hGF hSF) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp B) ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map
        (show F ⟶ (J T).toPseudofunctor.comp B from
          B₀.restrict ▸ (J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp B)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (e.hom.app z))
    (c : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice F hGF hSF)).X,
      (StackOver.ofSlice F hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hGF hSF),
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left))
    (_ : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice F hGF hSF).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hGF hSF)).app
          ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F y.base).map ((F.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)))
    (cell : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice F hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left.vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp
        (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩).left))
    (_ : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩) (X := ⟨_, hGX, hSX⟩) B₀ ⟨B, rfl⟩ α i
      e cell) :
    HasChangeGroupCells (F := ⟨F, hGF, hSF⟩) (X := ⟨_, hGX, hSX⟩) ρ i
      (sliceExtensionDmStackGroupAction hGX hSX s)
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell) θ := by
  have hK : B₀.action = Trv[T,K] := by assumption
  have hcSpec : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice F hGF hSF).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hGF hSF)).app
          ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F y.base).map ((F.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)) := by
    assumption
  have hcell : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩) (X := ⟨_, hGX, hSX⟩) B₀
      ⟨B, rfl⟩ α i e cell := by assumption
  obtain ⟨B₁, hB⟩ := B₀
  subst hB
  exact hasChangeGroupCells_of_componentsAt ρ hGF hSF hGX hSX hK α i e vertical
    (coherentActionMorphism_left (X := ⟨_, hGF, hSF⟩) ⟨_, rfl⟩)
    (coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) ⟨B, rfl⟩) c hcSpec cell
    ((hasCoherentActionCellComponents_iff hGF hSF hGX hSX α i e cell).mp hcell) N θ hθ

end HodgeAtoms
