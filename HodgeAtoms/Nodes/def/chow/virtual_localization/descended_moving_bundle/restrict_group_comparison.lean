module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.moving_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.equivariant
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api

/-!
# The comparison of an equivariant map restricted along a homomorphism of groups
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A comparison of cells exists for the equivariant map restricted along a homomorphism of groups. -/
theorem exists_restrictGroup_comparison {S : Scheme.{u}} {G T : Grp (Over S)} (ρ : G ⟶ T)
    (F X : FppfSliceStack S) (A₀ : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (Triv[T, F]).action ⟶ A₀.action) (i : StackOver.Hom (OnBase F) (OnBase X))
    (hi : i = coherentActionUnderlyingMap T F (Triv[T, F]) X A₀ α) :
    let A := A₀.restrictGroup (yonedaGrp.map ρ)
    ∃ e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (Triv[G, F]).restrict ▸ A.restrict ▸
            (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft (restrictTrivialEquivariant ρ F X A₀ α)),
      ∀ z, (CoGrothendieck.forget X.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z) := by
  subst hi
  obtain ⟨e, v, -⟩ := exists_restrictGroup_cells ρ F X A₀ α _
    (coherentActionUnderlyingMapComparison T F (Triv[T, F]) X A₀ α)
    (coherentActionUnderlyingMapComparison_vertical T F (Triv[T, F]) X A₀ α)
  exact ⟨e, v⟩

end HodgeAtoms
