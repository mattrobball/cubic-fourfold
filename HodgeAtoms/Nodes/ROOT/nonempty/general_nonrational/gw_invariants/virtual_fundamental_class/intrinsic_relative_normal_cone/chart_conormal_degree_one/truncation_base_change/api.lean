module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change

/-!
# The map of an object to its conormal truncation, unfolded
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe v w

/-- The map to the module in degree minus one is the truncation, the given identification and the shift. -/
theorem conormalTruncationMap_def {E : Type v} [Category.{w} E] [Abelian E] [HasDerivedCategory.{w} E]
    {L : DerivedCategory E} {M : E}
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) :
    conormalTruncationMap e = (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ e.hom ≫
      (((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).app M).hom := by
  rfl

end HodgeAtoms.Stack
