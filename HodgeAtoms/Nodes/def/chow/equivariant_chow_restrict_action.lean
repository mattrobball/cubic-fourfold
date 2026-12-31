module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

variable {S : Scheme.{u}} {H T : {G : Grp (Over S) // IsSplitTorusOver G}}

/-- Restrict a coherent action by precomposing with the group homomorphism.
The underlying stack and its separated finite-type Deligne–Mumford property are unchanged. -/
@[blueprint "equivariant_chow_restrict_action"]
def EquivariantDMStack.restrictGroup (ρ : H.val ⟶ T.val)
    (X : EquivariantDMStack S T) : EquivariantDMStack S H where
  stack := X.stack
  action := X.action.restrictGroup (yonedaGrp.map ρ)
  isDM := X.isDM

variable {R : Type u} [CommRing R] {r s : ℕ}

local notation "Torus" A:max n:max => TauCeti.SplitTorus.groupScheme A (ULift (Fin n))

/-- Restrict the action along a homomorphism of the standard split tori over `Spec R`. -/
def AffineEquivariantDMStack.restrictGroup (ρ : Torus R s ⟶ Torus R r)
    (X : AffineEquivariantDMStack R r) : AffineEquivariantDMStack R s :=
  EquivariantDMStack.restrictGroup ρ X

variable {k : Type u} [Field k]

/-- Restriction of an equivariant morphism on the field specialization. -/
@[no_expose] def AffineEquivariantDMStack.restrictGroupHom (ρ : Torus k s ⟶ Torus k r)
    {X Y : AffineEquivariantDMStack k r}
    (f : X.action.action ⟶ Y.action.action) :
    (X.restrictGroup ρ).action.action ⟶ (Y.restrictGroup ρ).action.action :=
  CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
    (A := X.action) (A' := Y.action) f

end HodgeAtoms.Stack
