module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr)

namespace HodgeAtoms

universe u

/-- Unfolding equation for `pullbackSquareTransport`. -/
theorem pullbackSquareTransport_eq {V' V C' C : Scheme.{u}} {k' : V' ⟶ C'} {g' : C' ⟶ C}
    {q : V' ⟶ V} {k : V ⟶ C} (e : k' ≫ g' = q ≫ k) {M : C.Modules} {M' : C'.Modules}
    (ν : (pullback g').obj M ≅ M') :
    pullbackSquareTransport e ν =
      (pullback k').mapIso ν.symm ≪≫ (pullbackComp k' g').app M ≪≫ (pullbackCongr e).app M := by
  rfl

end HodgeAtoms
