module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The clauses of `IsConormalBaseChange`: an ideal-sheaf comparison over the ambient base
change and its compatibility with the conormal comparison. -/
theorem isConormalBaseChange_clauses
    {C P C' P' : Scheme.{u}} {i : C ⟶ P} [IsClosedImmersion i]
    {i' : C' ⟶ P'} [IsClosedImmersion i'] {h : P' ⟶ P} {g' : C' ⟶ C}
    {w : g' ≫ i = i' ≫ h}
    {N : (Scheme.Modules.pullback g').obj i.conormal.obj ≅ i'.conormal.obj}
    (hN : IsConormalBaseChange w N) :
    ∃ μ : (Scheme.Modules.pullback h).obj i.ker.sheaf ⟶ i'.ker.sheaf,
      μ ≫ i'.ker.sheafι = (Scheme.Modules.pullback h).map i.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso h).hom ∧
      (Scheme.Modules.pullback g').map i.conormalObjIsoPullbackKer.hom ≫
          (Scheme.Modules.pullbackComp g' i).hom.app _ ≫
          (Scheme.Modules.pullbackCongr w).hom.app _ ≫
          (Scheme.Modules.pullbackComp i' h).inv.app _ ≫
          (Scheme.Modules.pullback i').map μ =
        N.hom ≫ i'.conormalObjIsoPullbackKer.hom := by
  exact hN

end HodgeAtoms
