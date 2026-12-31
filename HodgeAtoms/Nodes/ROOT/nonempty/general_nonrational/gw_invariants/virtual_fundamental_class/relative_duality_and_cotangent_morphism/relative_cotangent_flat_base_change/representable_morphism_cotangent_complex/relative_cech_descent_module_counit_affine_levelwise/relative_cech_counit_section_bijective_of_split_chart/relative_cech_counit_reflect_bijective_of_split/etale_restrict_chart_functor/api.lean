module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The chart restriction functor is the module pullback along the induced étale
ringed-topos morphism of the chart morphism. -/
theorem restrictChartFunctor_eq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    restrictChartFunctor hX W =
      Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism W.v hX (algebraicSpace_isDeligneMumford W.V)) := by
  rw [restrictChartFunctor]

end HodgeAtoms.Stack
