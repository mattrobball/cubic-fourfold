module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.virtual_class_eq_behrend_fantechi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_smooth_ordinary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.LocallyCartesianClosed.ChosenPullbacksAlong
public import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.List

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

/-- In the expected degree, smoothness makes the virtual class fundamental. -/
@[blueprint "degree_zero_three_point_expected_degree_eq"]
theorem degreeZero_threePoint_expectedDegreeEq (Y : SmoothProjectiveComplexVariety) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    let d := hd.choose
    let M₃ := stableMapDMRealization Y 3 0
    let hM₃data := stableMapDMRealization_properties.{0} Y 3 0
    let hM₃ : SeparatedDM(M₃) := ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
    let wholeM₃ := (top_isClosedSubstack M₃.X).choose
    SmoothAlgebraicStackOfDimension M₃ (d : ℤ) →
      virtualFundamentalClass Y 3 0 (d : ℤ) =
        closedSubstackFundamentalChowClass M₃ hM₃ wholeM₃ (d : ℤ) := by
  intro hd d M₃ hM₃data hM₃ wholeM₃ hSmooth
  haveI : SmoothOfRelativeDimension d Y.structureMap := hd.choose_spec
  have hM : IsSeparatedDMFiniteType (stableMapDMRealization Y 3 0) := hM₃
  obtain ⟨B, b, hB, p, r₁, r₀, E, witness, hDegree, hEq⟩ :=
    virtualClass_eq_behrendFantechi Y d 3 0
  have hDeg : b + (r₀ : ℤ) - (r₁ : ℤ) = (d : ℤ) := by
    simp only [map_zero] at hDegree
    omega
  have smooth' : SmoothAlgebraicStackOfDimension (stableMapDMRealization Y 3 0)
      (b + (r₀ : ℤ) - r₁) := by
    rw [hDeg]
    exact hSmooth
  have hOrd := behrendFantechi_smoothOrdinary hM hB p r₁ r₀ E witness smooth'
  have key := hEq.trans hOrd
  rw [← hDeg]
  have hdef : ordinaryFundamentalClass (stableMapDMRealization Y 3 0)
      (b + (r₀ : ℤ) - r₁) hM.1 hM.2.1 hM.2.2 smooth' =
      closedSubstackFundamentalChowClass M₃ hM₃ wholeM₃ (b + (r₀ : ℤ) - r₁) := rfl
  rw [hdef] at key
  exact key

end HodgeAtoms
