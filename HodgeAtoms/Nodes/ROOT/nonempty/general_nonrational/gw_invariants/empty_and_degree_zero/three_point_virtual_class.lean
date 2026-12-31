module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_expected_degree
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- The virtual class of `M_{0,3}(Y,0)` is its ordinary fundamental class in every degree. -/
@[blueprint "degree_zero_three_point_virtual_class"]
theorem degreeZero_threePoint_virtualClass (Y : SmoothProjectiveComplexVariety) :
    let M₃ := stableMapDMRealization Y 3 0
    let hM₃data := stableMapDMRealization_properties.{0} Y 3 0
    let hM₃ : SeparatedDM(M₃) := ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
    let wholeM₃ := (top_isClosedSubstack M₃.X).choose
    ∀ k, virtualFundamentalClass Y 3 0 k =
      closedSubstackFundamentalChowClass M₃ hM₃ wholeM₃ k := by
  intro M₃ hM₃data hM₃ wholeM₃ k
  by_cases hk : k = ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ)
  · rw [hk]
    have hSmooth := degreeZero_threePoint_smoothModuli Y
    exact degreeZero_threePoint_expectedDegreeEq Y hSmooth
  · have hVan := degreeZero_threePoint_classVanishing Y k hk
    rw [hVan.1, hVan.2]

end HodgeAtoms
