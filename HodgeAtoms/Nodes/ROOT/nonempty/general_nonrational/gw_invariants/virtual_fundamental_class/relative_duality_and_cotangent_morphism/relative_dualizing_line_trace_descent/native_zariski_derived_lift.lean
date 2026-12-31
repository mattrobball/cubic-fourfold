module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The degreewise native coefficient lift, localized at quasi-isomorphisms. -/
@[blueprint "native_zariski_derived_lift"]
noncomputable def nativeZariskiDerivedLift (X : Scheme.{u}) :
    let M := SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1)
    letI : HasDerivedCategory.{u+1} M := zariskiHasDerivedCategory X
    DerivedCategory X.Modules ⥤ DerivedCategory M := by
  intro M
  letI : HasDerivedCategory.{u+1} M := zariskiHasDerivedCategory X
  let h := private_decl% (nativeZariskiModuleLift_exact X)
  letI := h.1
  letI := h.2.1
  letI := h.2.2
  exact (nativeZariskiModuleLift X).mapDerivedCategory

end HodgeAtoms.SchemeEtaleZariski
