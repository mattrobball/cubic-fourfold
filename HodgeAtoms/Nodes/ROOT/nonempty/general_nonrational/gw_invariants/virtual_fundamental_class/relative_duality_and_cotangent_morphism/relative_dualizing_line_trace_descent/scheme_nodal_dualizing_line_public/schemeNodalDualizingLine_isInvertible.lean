module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonoidalCategory

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line

open etale_invertible_sheaf_effective_descent (invertibleSheafPseudofunctor effectiveDescent)



variable {B S C : Scheme.{u}}
  (sS : S ⟶ B) (sC : C ⟶ B)
  (f : C ⟶ S) (hf_comm : f ≫ sS = sC) [TauCeti.AlgebraicGeometry.PrestableFamily f]




/-- The descended sheaf is invertible. -/
theorem schemeNodalDualizingLine_isInvertible :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C
      (schemeNodalDualizingLine sS sC f hf_comm) :=
  (schemeNodalDualizingDescent sS sC f hf_comm).1.property




end HodgeAtoms
