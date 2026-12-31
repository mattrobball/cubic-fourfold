module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack.MarkedCurveSections

universe u

theorem marking_app (n : ℕ) (i : Fin n) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (marking.{u} n i).app b = (markingFunctor.{u} n i b.as.unop).toCatHom := by
  rfl

end HodgeAtoms.Stack.MarkedCurveSections
