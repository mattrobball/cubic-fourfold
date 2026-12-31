module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs

public section

open CategoryTheory AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr)

namespace HodgeAtoms

universe u

/-- The inverse of `pullbackSquareTransport` expressed as a composition of the congruence,
composition, and pulled-back comparison morphisms. -/
theorem pullbackSquareTransport_inv {V' V C' C : Scheme.{u}} {k' : V' ⟶ C'} {g' : C' ⟶ C}
    {q : V' ⟶ V} {k : V ⟶ C} (e : k' ≫ g' = q ≫ k) {M : C.Modules} {M' : C'.Modules}
    (ν : (pullback g').obj M ≅ M') :
    (pullbackSquareTransport e ν).inv =
      (pullbackCongr e).inv.app M ≫ (pullbackComp k' g').inv.app M ≫ (pullback k').map ν.hom := by
  unfold pullbackSquareTransport
  simp only [Iso.trans_inv, Iso.app_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]

end HodgeAtoms
