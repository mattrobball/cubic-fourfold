module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Oet[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX

/-- `etaleModuleIdIso` is the module-pullback two-morphism comparison selected for the étale
ringed-topos identity isomorphism, followed by the module-pullback identity comparison. -/
theorem etaleModuleIdIso_eq (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    etaleModuleIdIso X hX =
      CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX) ≪≫
        CategoryTheory.Sheaf.modulePullbackIdIso.{u + 1} (Oet[X]) := by
  rfl

end HodgeAtoms
