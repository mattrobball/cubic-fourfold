module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.split_cover
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open SemiCartesianMonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Transport rigidity across the given realization. -/
theorem section_rigid_of_dm_realization (Z : StackOver S) (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (F : SchPseudofunctor.{0}) (ht : Z.X.toSchPseudofunctor = F) :
    ∀ {x y : F.CoGrothendieck} (p : y ⟶ x),
      GeometricallyConnected p.base → Flat p.base → LocallyOfFinitePresentation p.base →
      ∀ (s : x ⟶ y), s ≫ p = 𝟙 x →
      ∀ a : y ⟶ y, a.base = 𝟙 _ → s ≫ a = s → a = 𝟙 _ := by
  subst F
  intro x y p hc hf hl s hs a ha he
  exact total_vertical_eq_id_of_section (Z := Z) hDM hSep p s hs a ha he

/-- Rigidity along split connected covers for the ordinary degree component. -/
theorem degreeStableMap_section_rigid
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over)) :
    letI := degreeStableMapProperty_isClosed X n β
    let P := (degreeStableMapProperty X n β).fullsubcategory
    ∀ {x y : (sliceExtension P).CoGrothendieck} (p : y ⟶ x),
      GeometricallyConnected p.base → Flat p.base → LocallyOfFinitePresentation p.base →
      ∀ (s : x ⟶ y), s ≫ p = 𝟙 x →
      ∀ a : y ⟶ y, a.base = 𝟙 _ → s ≫ a = s → a = 𝟙 _ := by
  intro P x y p
  have dm := stableMapDMRealization_dm X n β
  have ht : (stableMapDMRealization X n β).X.toSchPseudofunctor =
      sliceExtension P := rfl
  exact @section_rigid_of_dm_realization (stableMapDMRealization X n β)
    dm.1 dm.2.1 (sliceExtension P) ht x y p

end HodgeAtoms.Stack
