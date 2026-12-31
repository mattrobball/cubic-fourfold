module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Compatibility of `sheafToModulesIso I` with the inclusions into the structure
sheaf: its forward map followed by the inclusion of `I.toModules` is `I.sheafι`. -/
theorem sheafToModulesIso_hom_idealIncl {X : Scheme.{u}} (I : X.IdealSheafData) :
    (sheafToModulesIso I).hom ≫
        (Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
          I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf) =
      I.sheafι := by
  refine Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s => ?_
  rfl

end HodgeAtoms
