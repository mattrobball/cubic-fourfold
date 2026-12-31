module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_is_prestack_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_is_prestack_over_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Morphisms of marked prestable families with an arbitrary extra section glue
over fppf covers: the section pseudofunctor is an fppf prestack. -/
@[blueprint "section_is_prestack"]
theorem markedCurveSectionData_isPrestack (n : ℕ) :
    (markedCurveSectionData.{u} n).curve.IsPrestack Scheme.fppfTopology := by
  exact markedCurveSectionData_isPrestack_of_base n (markedCurveStack_isPrestack n)

end HodgeAtoms.Stack
