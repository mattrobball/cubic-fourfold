module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

public section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

/-- The étale tensor unit identification is the localization comparison on the unit complex. -/
theorem etaleDerivedTensorUnitIso_eq (M : StackInGroupoids.{u}) :
    etaleDerivedTensorUnitIso M =
      (DerivedCategory.quotientCompQhIso (DifferentialStackModules M)).app
        (HomologicalComplex.tensorUnit (DifferentialStackModules M) (ComplexShape.up ℤ)) := by
  rfl

end HodgeAtoms.Stack
