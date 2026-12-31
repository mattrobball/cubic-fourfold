module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up
import all HodgeAtoms.Nodes.«def».normalized_blow_up

/-!
# Unfolding the definition of a normalized blow-up
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- The defining property of a normalized blow-up. -/
theorem isNormalizedBlowUp_iff {X X' : Scheme.{u}} (I : X.IdealSheafData) (f : X' ⟶ X) :
    IsNormalizedBlowUp I f ↔
      IsIntegral X' ∧ (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) ∧
        ∃ ν : X' ⟶ I.blowUp, IsIntegralHom ν ∧ Stacks.AlgebraicGeometry.IsBirational ν ∧
          ν ≫ I.blowUpπ = f :=
  Iff.rfl

end HodgeAtoms
