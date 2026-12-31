module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.differential

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry

universe u


/-- A realization isomorphism for differentials is determined on the universal derivation. -/
theorem chartDifferentialIso_ext {X Y : Scheme.{u}} (p : X ⟶ Y)
    {N : PresheafOfModules.{u+1} X.ringCatSheaf.obj}
    (f g : uliftModulePresheaf.{u+1} X.ringCatSheaf.obj (schemeDifferentialPair p).1.val ≅ N)
    (h : ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      f.hom.app (op U) (ULift.up ((schemeDifferentialPair p).2.d x)) =
      g.hom.app (op U) (ULift.up ((schemeDifferentialPair p).2.d x))) : f = g := by
  apply Iso.ext
  apply (cancel_mono g.inv).mp
  apply chartDifferentialModel_unique p (schemeDifferentialPair p).1
  intro U x
  exact congrArg (g.inv.app (op U)) (h U x)

end HodgeAtoms.Stack
