module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace SimplicialSpaceEtaleSite

/-- Restriction of sheaves of modules on the total étale site of a semisimplicial algebraic
space `D` to the small étale site of the algebraic space underlying an object `U` of the
total site: restrict to the degree of `U` (`degreeModuleRestriction`), then restrict to the
étale chart `U.left → D_n` of that degree (`restrictChartFunctor`). -/
@[blueprint "simplicial_chart_module_restriction"]
def chartModuleRestriction {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (U : SimplicialSpaceEtaleSite D) :
    SheafOfModules.{u + 1} (ringCatSheaf (structureSheaf D)) ⥤
      SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace U.obj.left).toSchPseudofunctor)) :=
  degreeModuleRestriction D U.obj.right ⋙
    restrictChartFunctor (algebraicSpace_isDeligneMumford (D.obj U.obj.right))
      ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
        (isEtaleSpaceHom_iff _).1 U.property⟩

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
