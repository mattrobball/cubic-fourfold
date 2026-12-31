module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_smooth_atlas
public import HodgeAtoms.Nodes.def.stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The groupoids of marked families with an arbitrary extra section are an fppf stack and
admit an Artin stack presentation. -/
@[blueprint "prestable_curve_section_artin"]
theorem markedCurveSectionData_isArtin (n : ℕ) :
    let D := markedCurveSectionData.{u} n
    ∃ h : D.curve.IsStack Scheme.fppfTopology,
      IsAlgebraicStack ⟨D.curve, D.isGroupoid, h⟩ := by
  have hDescent : (markedCurveSectionData.{u} n).curve.IsStack Scheme.fppfTopology :=
    markedCurveSectionData_isStack n
  refine ⟨hDescent, ⟨markedCurveSectionData_diagonal n hDescent,
    markedCurveSectionData_smoothAtlas n hDescent⟩⟩

end HodgeAtoms.Stack
