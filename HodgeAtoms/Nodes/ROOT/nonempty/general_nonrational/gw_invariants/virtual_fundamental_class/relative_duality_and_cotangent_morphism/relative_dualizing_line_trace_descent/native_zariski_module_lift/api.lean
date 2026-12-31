module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The lifted module of a native Zariski module is the sheafification of its lifted presheaf. -/
@[blueprint "native_zariski_module_lift_obj"]
theorem nativeZariskiModuleLift_obj (X : Scheme.{u}) (M : X.Modules) :
    (nativeZariskiModuleLift X).obj M =
      (PresheafOfModules.sheafification (𝟙 _)).obj ((nativeZariskiPresheafLift X).obj M) :=
  rfl

end HodgeAtoms.SchemeEtaleZariski
