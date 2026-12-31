module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The scheme base-change clause of `IsNormalizedSchemeTraceFamily`: for every Cartesian
square of schemes with compact quasi-separated data, the scheme nodal trace base-change
square holds. -/
theorem IsNormalizedSchemeTraceFamily_baseChange (tr : SchemeNodalTraceFamily.{u})
    (h : IsNormalizedSchemeTraceFamily tr) {C T C' T' : Scheme.{u}}
    (p : C ⟶ T) [CompactSpace T] [CompactSpace C]
    [QuasiSeparatedSpace T] [QuasiSeparatedSpace C] [PrestableFamily p]
    (g : T' ⟶ T) (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g)
    [CompactSpace T'] [QuasiSeparatedSpace T'] :
    SchemeNodalTraceBaseChangeSquare tr sq :=
  h.1 p g k r sq

end HodgeAtoms
