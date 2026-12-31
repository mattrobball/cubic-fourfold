module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_hom_amalgamation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_hom_amalgamation_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Adding an arbitrary section preserves the prestack condition once isomorphisms
of the underlying marked curve families already glue. -/
@[blueprint "section_is_prestack_over_base"]
theorem markedCurveSectionData_isPrestack_of_base (n : ℕ)
    (hBase : (markedCurveStack.{u} n).IsPrestack Scheme.fppfTopology) :
    (markedCurveSectionData.{u} n).curve.IsPrestack Scheme.fppfTopology := by
  cases (markedCurveSectionData.{u} n).curve_isCurve
  refine ⟨?_⟩
  intro S M N
  apply (isSheaf_iff_isSheaf_of_type _ _).2
  intro U R hR x hx
  obtain ⟨t, ht⟩ := markedCurveSectionData_hom_amalgamation n hBase M N U R hR x hx
  refine ⟨t, ht, ?_⟩
  intro t' ht'
  exact (markedCurveSectionData_hom_amalgamation_unique n hBase M N U R hR x hx t t' ht ht').symm

end HodgeAtoms.Stack
