module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- Restricting the identity equivariant morphism gives the identity. -/
theorem AffineEquivariantDMStack.restrictGroupHom_id (ρ : Torus s ⟶ Torus r)
    (X : AffineEquivariantDMStack k r) :
    AffineEquivariantDMStack.restrictGroupHom ρ (𝟙 X.action.action) =
      𝟙 (X.restrictGroup ρ).action.action := by
  rfl

end HodgeAtoms.Stack
