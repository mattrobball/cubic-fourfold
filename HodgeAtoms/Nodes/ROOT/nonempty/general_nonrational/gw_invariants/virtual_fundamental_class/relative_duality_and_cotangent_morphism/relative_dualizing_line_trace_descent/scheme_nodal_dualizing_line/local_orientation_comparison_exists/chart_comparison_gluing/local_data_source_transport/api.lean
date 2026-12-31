module
public import Hironaka.Scheme.Modules.AffineLocal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.local_data_source_transport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.local_data_source_transport
public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry

universe u

/-- Unfolding equation for `chartComparisonSourceIsoOfSource`. -/
theorem chartComparisonSourceIsoOfSource_eq
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (σ' : {σ' : (↑V' : Scheme.{u}) ⟶ X // σ' ≫ g = V'.ι})
    (P : Y.Modules) :
    chartComparisonSourceIsoOfSource g σ' P =
      (Scheme.Modules.overIso P V').symm ≪≫
        (Scheme.Modules.overEquiv V').inverse.mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback V'.ι).app P) ≪≫
        (Scheme.Modules.overEquiv V').inverse.mapIso
          ((Scheme.Modules.pullbackCongr σ'.2.symm).app P ≪≫
            ((Scheme.Modules.pullbackComp σ'.1 g).app P).symm) := by
  rfl

end HodgeAtoms
