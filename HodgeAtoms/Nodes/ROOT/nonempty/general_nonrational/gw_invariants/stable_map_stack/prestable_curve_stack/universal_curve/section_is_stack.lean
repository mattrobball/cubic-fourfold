module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_is_prestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_ess_surj
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The pseudofunctor of marked prestable families with an arbitrary extra section
is an fppf stack. -/
@[blueprint "prestable_curve_section_is_stack"]
theorem markedCurveSectionData_isStack (n : ℕ) :
    (markedCurveSectionData.{u} n).curve.IsStack Scheme.fppfTopology := by
  have hpre := markedCurveSectionData_isPrestack n
  haveI := hpre
  refine { essSurj_of_sieve := ?_ }
  intro S R hR
  exact markedCurveSectionData_essSurj n hpre R hR

end HodgeAtoms.Stack
