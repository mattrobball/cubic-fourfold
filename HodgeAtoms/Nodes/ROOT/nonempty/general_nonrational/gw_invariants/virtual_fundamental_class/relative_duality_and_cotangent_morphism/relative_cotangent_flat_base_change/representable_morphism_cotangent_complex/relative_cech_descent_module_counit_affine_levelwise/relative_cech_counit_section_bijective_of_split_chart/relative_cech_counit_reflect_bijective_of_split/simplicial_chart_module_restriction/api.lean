module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace SimplicialSpaceEtaleSite

/-- The chart restriction at `U` is degree restriction to the degree of `U` followed by
restriction to the étale chart `U.left → D_n`. -/
theorem chartModuleRestriction_eq {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (U : SimplicialSpaceEtaleSite D) :
    chartModuleRestriction U =
      degreeModuleRestriction D U.obj.right ⋙
        restrictChartFunctor (algebraicSpace_isDeligneMumford (D.obj U.obj.right))
          ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
            (isEtaleSpaceHom_iff _).1 U.property⟩ := by
  rw [chartModuleRestriction]

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
