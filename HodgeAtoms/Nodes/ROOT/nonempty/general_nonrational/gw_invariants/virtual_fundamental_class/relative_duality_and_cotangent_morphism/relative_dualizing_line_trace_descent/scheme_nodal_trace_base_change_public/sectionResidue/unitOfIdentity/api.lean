module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedStructureSheafUnit_apply

public section

open CategoryTheory AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedAdjunction
  derivedPullbackStructureSheafIso derivedStructureSheafUnit)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The canonical map `structureSheafIdentityUnit S` agrees with `derivedStructureSheafUnit (𝟙 S)`. -/
theorem structureSheafIdentityUnit_eq_derivedStructureSheafUnit (S : Scheme.{u}) :
    structureSheafIdentityUnit S = derivedStructureSheafUnit (𝟙 S) := by
  have h : structureSheafIdentityUnit S =
      (derivedAdjunction (𝟙 S)).homEquiv _ _ (derivedPullbackStructureSheafIso (𝟙 S)).hom := by
    rfl
  rw [h, Adjunction.homEquiv_unit, Scheme.Modules.derivedStructureSheafUnit_apply]

end HodgeAtoms
