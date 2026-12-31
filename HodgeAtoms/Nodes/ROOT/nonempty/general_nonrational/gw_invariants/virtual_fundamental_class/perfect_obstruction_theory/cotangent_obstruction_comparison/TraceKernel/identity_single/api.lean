module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The forward map of the identity isomorphism for ordinary module pullback on a
Deligne-Mumford stack is the inverse of the functorial identity comparison for
étale module pullback, evaluated at the module. -/
theorem dmModulePullbackIdIso_hom_eq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : DifferentialStackModules X) :
    (dmModulePullbackIdIso hX M).hom = (HodgeAtoms.etaleModuleIdIso X hX).inv.app M := by rfl

/-- The forward map of the two-morphism isomorphism for ordinary module pullback on
Deligne-Mumford stacks is the functorial two-morphism comparison for étale module
pullback, evaluated at the module. -/
theorem dmModulePullbackTwoIso_hom_eq {X₁ X₂ : StackInGroupoids.{u}}
    (h₁ : IsDeligneMumford X₁) (h₂ : IsDeligneMumford X₂)
    {a b : StackInGroupoids.Hom X₂ X₁} (α : Cell(X₂, X₁; a, b))
    (M : DifferentialStackModules X₁) :
    (dmModulePullbackTwoIso h₁ h₂ α M).hom =
      (HodgeAtoms.etaleModuleTwoIso α h₁ h₂).hom.app M := by rfl

end HodgeAtoms.Stack
