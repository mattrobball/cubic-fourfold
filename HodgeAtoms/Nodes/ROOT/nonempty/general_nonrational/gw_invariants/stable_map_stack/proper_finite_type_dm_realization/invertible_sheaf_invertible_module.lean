module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The underlying module of an invertible sheaf is invertible in the Stacks sense. -/
@[blueprint "HodgeAtoms.invertibleSheaf_isInvertibleModule"]
theorem invertibleSheaf_isInvertibleModule {C : Scheme.{u}}
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    Stacks.Ample.IsInvertibleModule C N.obj := by
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry C.presheaf _ N.obj).mp
    (BlowupCoefficientRings.invertibleSheafStacksIsInvertible N)

end HodgeAtoms
