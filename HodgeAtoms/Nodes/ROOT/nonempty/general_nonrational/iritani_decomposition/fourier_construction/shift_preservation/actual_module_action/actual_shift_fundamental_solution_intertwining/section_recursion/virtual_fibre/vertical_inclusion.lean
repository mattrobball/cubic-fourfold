module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
set_option backward.isDefEq.respectTransparency false

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Let `c : Y ⟶ S` be the composite of `p : Y ⟶ B` and `b : B ⟶ S`. Families of stable maps to the fibres of
`Y` over `B`, seen as families of stable maps to `Y` over `S`. -/
@[blueprint "HodgeAtoms.Stack.verticalInclusion"]
noncomputable def verticalInclusion {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (c : Y ⟶ S)
    (h : p ≫ b = c) (n : ℕ) (m : Fin n) :
    sliceExtension (stableMapSlicePseudofunctor p n) ⟶
      sliceExtension (stableMapObjectProperty c n).fullsubcategory := by
  subst h
  exact (verticalStableMapComparison p b n m).choose

/-- When the structure map is the composite itself, the inclusion is the comparison of
`verticalStableMapComparison`. -/
theorem verticalInclusion_rfl {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ) (m : Fin n) :
    verticalInclusion p b (p ≫ b) rfl n m = (verticalStableMapComparison p b n m).choose := by
  rfl

/-- Let `V` be a smooth projective variety with a map `p : V ⟶ B`. A map `Φ` from the stack of stable maps to
`V` of class `β` to the stack of stable maps to the fibres of `p` is the vertical form of the universal stable
map when it gives back the universal stable map to `V`. -/
@[blueprint "HodgeAtoms.Stack.IsVerticalForm"]
structure IsVerticalForm (V : SmoothProjectiveComplexVariety) {B : Scheme.{0}} (p : V.scheme ⟶ B)
    (b : B ⟶ Spec (CommRingCat.of ℂ)) (h : p ≫ b = V.structureMap) (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (Φ : St[(stableMapDMRealization V n β).X] ⟶ sliceExtension (stableMapSlicePseudofunctor p n)) :
    Prop where
  /-- The two families of marked maps to `V` agree. -/
  iso : Nonempty ((show St[(stableMapDMRealization V n β).X] ⟶
        sliceExtension (markedMapSlicePseudofunctor V.structureMap n) from
      sliceExtensionMap (degreeStableMapProperty V n β).ι) ≅
    (Φ ≫ verticalInclusion p b V.structureMap h n m) ≫
      sliceExtensionMap (stableMapObjectProperty V.structureMap n).ι)

end HodgeAtoms.Stack
