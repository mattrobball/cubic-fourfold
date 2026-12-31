module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

public section

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `flfEval`. -/
theorem flfEval_eq {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) :
    flfEval E = E.obj ◁ eqToHom (FiniteLocallyFreeSheaf.dual_obj E) ≫
      (ihom.ev E.obj).app (𝟙_ T.Modules) := by rfl

end HodgeAtoms.Stack
