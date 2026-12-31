module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A morphism `f : X' ⟶ X` is a normalized blow-up of `X` along the ideal `I` when `X'` is an
integral scheme with integrally closed local rings and `f` is an integral birational morphism
from `X'` to the blow-up of `X` along `I` followed by the blow-up projection. -/
@[blueprint "def.normalized_blow_up"]
def IsNormalizedBlowUp {X X' : Scheme.{u}} (I : X.IdealSheafData) (f : X' ⟶ X) : Prop :=
  IsIntegral X' ∧ (∀ x : X', IsIntegrallyClosed (X'.presheaf.stalk x)) ∧
    ∃ ν : X' ⟶ I.blowUp, IsIntegralHom ν ∧ Stacks.AlgebraicGeometry.IsBirational ν ∧
      ν ≫ I.blowUpπ = f

end HodgeAtoms
