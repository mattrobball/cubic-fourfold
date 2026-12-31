module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.fundamental_support_whole_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.fundamental_support_integral_cycle_support


@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

/-- The whole degree-zero three-point moduli stack has no fundamental-cycle components away from its dimension. -/
@[blueprint "degree_zero_three_point_class_vanishing.fundamental_support"]
theorem degreeZero_threePoint_fundamentalClassVanishing (Y : SmoothProjectiveComplexVariety) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    let d := hd.choose
    let M₃ := stableMapDMRealization Y 3 0
    let hM₃data := stableMapDMRealization_properties.{0} Y 3 0
    let hM₃ : SeparatedDM(M₃) := ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
    let wholeM₃ := (top_isClosedSubstack M₃.X).choose
    ∀ k, k ≠ (d : ℤ) →
      closedSubstackFundamentalChowClass M₃ hM₃ wholeM₃ k = 0 := by
  intro hd d M₃ hM₃data hM₃ wholeM₃ k hk
  obtain ⟨I, hIW, hIdim⟩ := degreeZero_threePoint_wholeIntegralSubstack Y
  exact integralClosedSubstackFundamentalChowClass_eq_zero
    M₃ hM₃ wholeM₃ I hIW d hIdim k hk

end HodgeAtoms
