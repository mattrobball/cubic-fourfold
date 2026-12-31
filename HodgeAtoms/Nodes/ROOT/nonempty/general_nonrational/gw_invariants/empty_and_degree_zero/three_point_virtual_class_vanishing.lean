module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.virtual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.fundamental
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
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

/-- Outside the expected degree, the virtual class and the fundamental class vanish. -/
@[blueprint "degree_zero_three_point_class_vanishing"]
theorem degreeZero_threePoint_classVanishing (Y : SmoothProjectiveComplexVariety) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    let d := hd.choose
    let M₃ := stableMapDMRealization Y 3 0
    let hM₃data := stableMapDMRealization_properties.{0} Y 3 0
    let hM₃ : SeparatedDM(M₃) := ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
    let wholeM₃ := (top_isClosedSubstack M₃.X).choose
    ∀ k, k ≠ (d : ℤ) →
      virtualFundamentalClass Y 3 0 k = 0 ∧
        closedSubstackFundamentalChowClass M₃ hM₃ wholeM₃ k = 0 := by
  intro hd d M₃ hM₃data hM₃ wholeM₃ k hk
  exact ⟨degreeZero_threePoint_virtualClassVanishing Y k hk,
    degreeZero_threePoint_fundamentalClassVanishing Y k hk⟩

end HodgeAtoms
