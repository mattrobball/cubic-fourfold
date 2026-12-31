module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test

public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- Restriction of an equivariant map of torus actions is restriction of the map of coherent
actions along the homomorphism of tori. -/
theorem AffineEquivariantDMStack.restrictGroupHom_eq (ρ : Torus s ⟶ Torus r)
    {X Y : AffineEquivariantDMStack k r} (f : X.action.action ⟶ Y.action.action) :
    AffineEquivariantDMStack.restrictGroupHom ρ f =
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := X.action) (A' := Y.action) f := by
  rfl

/-- The unit property of induction, stated with restriction of coherent actions. -/
theorem isTorusInductionUnit_iff (ρ : Torus s ⟶ Torus r)
    (E : AffineEquivariantDMStack k s) (W : AffineEquivariantDMStack k r)
    (i : E.action.action ⟶ (W.action.restrictGroup (yonedaGrp.map ρ)).action) :
    IsTorusInductionUnit ρ E W i ↔
      ∀ (Y : AffineEquivariantDMStack k r)
        (f : E.action.action ⟶ (Y.action.restrictGroup (yonedaGrp.map ρ)).action),
        ∃ g : W.action.action ⟶ Y.action.action,
          Nonempty (i ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
            (A := W.action) (A' := Y.action) g ≅ f) ∧
          ∀ h : W.action.action ⟶ Y.action.action,
            Nonempty (i ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
              (A := W.action) (A' := Y.action) h ≅ f) → Nonempty (g ≅ h) :=
  Iff.rfl

end HodgeAtoms.Stack
