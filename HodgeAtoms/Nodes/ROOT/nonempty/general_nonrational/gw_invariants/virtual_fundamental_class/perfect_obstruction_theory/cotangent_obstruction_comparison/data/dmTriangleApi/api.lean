module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- `dmModulePullbackCompIso` is the object at `M` of the functorial composition comparison
for étale module pullback. -/
theorem dmModulePullbackCompIso_eq {X₁ X₂ X₃ : StackInGroupoids.{u}}
    (h₁ : IsDeligneMumford X₁) (h₂ : IsDeligneMumford X₂) (h₃ : IsDeligneMumford X₃)
    (a : StackInGroupoids.Hom X₂ X₁) (b : StackInGroupoids.Hom X₃ X₂)
    (M : DifferentialStackModules X₁) :
    dmModulePullbackCompIso h₁ h₂ h₃ a b M =
      (HodgeAtoms.etaleModuleCompIso a b h₁ h₂ h₃).app M := by
  rfl

/-- `dmModulePullbackTwoIso` is the object at `M` of the functorial two-morphism comparison
for étale module pullback. -/
theorem dmModulePullbackTwoIso_eq {X₁ X₂ : StackInGroupoids.{u}}
    (h₁ : IsDeligneMumford X₁) (h₂ : IsDeligneMumford X₂)
    {a b : StackInGroupoids.Hom X₂ X₁} (α : Cell(X₂, X₁; a, b))
    (M : DifferentialStackModules X₁) :
    dmModulePullbackTwoIso h₁ h₂ α M =
      (HodgeAtoms.etaleModuleTwoIso α h₁ h₂).app M := by
  rfl

end HodgeAtoms.Stack
