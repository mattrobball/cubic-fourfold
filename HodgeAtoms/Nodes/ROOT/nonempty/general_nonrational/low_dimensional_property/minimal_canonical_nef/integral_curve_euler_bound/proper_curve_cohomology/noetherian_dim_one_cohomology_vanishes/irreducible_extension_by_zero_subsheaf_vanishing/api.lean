module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Sheaves.ExtensionByZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.irreducible_extension_by_zero_subsheaf_vanishing

public section

open CategoryTheory TopCat TopologicalSpace

universe u

namespace HodgeAtoms

/-- Unfolding equation for `integerExtensionByZero`. -/
theorem integerExtensionByZero_eq {T : TopCat.{u}} (W : Opens T) :
    integerExtensionByZero W =
      (W.extendByZero AddCommGrpCat.{u}).obj
        ((constantSheaf (Opens.grothendieckTopology W) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  rfl

end HodgeAtoms
