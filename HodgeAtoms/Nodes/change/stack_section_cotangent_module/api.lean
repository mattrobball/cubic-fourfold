module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import all HodgeAtoms.Nodes.change.stack_section_cotangent_module
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms.Stack

/-- The cotangent module along a section is the pullback of the relative differentials. -/
theorem stackSectionCotangentModule_eq {S C : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hC : IsDeligneMumford C)
    (p : StackInGroupoids.Hom C S) (σ : StackInGroupoids.Hom S C) :
    stackSectionCotangentModule hS hC p σ = (dmModulePullback σ hC hS).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hS hC).structureMap).1 := by
  rw [dmModulePullback_def]
  rfl

end HodgeAtoms.Stack
