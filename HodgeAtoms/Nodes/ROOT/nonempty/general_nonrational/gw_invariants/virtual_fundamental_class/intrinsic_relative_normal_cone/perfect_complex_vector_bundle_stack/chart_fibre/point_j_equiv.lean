module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.ULift
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-!
# The functor `J = C F ⋙ AsSmall.up`

The total comparison of the slice extension of a pseudofunctor `F` followed by the universe
smallness equivalence `AsSmall.up` is an equivalence of categories.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- The composite of the total slice-extension comparison with `AsSmall.up` is an
equivalence of categories. -/
theorem sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}) :
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}).IsEquivalence := by
  haveI : (sliceExtensionTotalComparison F).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence F
  haveI : (AsSmall.up.{0, 1, 1} : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck).IsEquivalence := by
    exact CategoryTheory.Equivalence.isEquivalence_functor
      (AsSmall.equiv (C := F.CoGrothendieck))
  exact Functor.isEquivalence_trans _ _

end HodgeAtoms.Stack
