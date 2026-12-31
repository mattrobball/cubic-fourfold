module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false in
/-- Any homomorphism out of the Borel-generated curve subgroup of an arbitrary complex scheme
with continuous `ℂˣ`-action that kills the equivariant divisor pairing kernel descends to the
equivariant numerical curve group. -/
@[blueprint "master_numerical_pairing_lift"]
theorem masterNumericalPairingLift
    (W : Over Base) [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)] :
    let H := borelGeneratedCurveSubgroup W
    let K := equivariantDivisorPairingKernel (ComplexPoint W) H
    ∀ φ : H →+ ℂ, K ≤ φ.ker →
      ∃ χ : EquivariantNumericalCurveGroup W →+ ℂ, ∀ β : H,
        χ (QuotientAddGroup.mk' K β) = φ β := by
  intro H1 K1 φ hK
  exact ⟨QuotientAddGroup.lift K1 φ hK, fun β => QuotientAddGroup.lift_mk' K1 hK β⟩

end HodgeAtoms
