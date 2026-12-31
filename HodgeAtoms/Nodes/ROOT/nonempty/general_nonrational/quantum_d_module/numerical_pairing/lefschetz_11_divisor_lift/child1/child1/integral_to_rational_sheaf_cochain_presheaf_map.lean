module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map_exists

public section

namespace HodgeAtoms

/-- The unique presheaf-level coefficient extension map from integral to rational singular
cochains, characterized by its value on each singular simplex. -/
@[blueprint "integral_to_rational_sheaf_cochain_presheaf_map"]
noncomputable def integralToRationalSheafCochainPresheafMap (X : TopCat.{0}) :
    AlgebraicTopology.Singular.singularCochainPresheafComplex ℤ X ⟶
      AlgebraicTopology.Singular.singularCochainPresheafComplex ℚ X :=
  Classical.choose (integralToRationalSheafCochainPresheafMap_exists ℤ ℚ (Int.castRingHom ℚ) X)

end HodgeAtoms
