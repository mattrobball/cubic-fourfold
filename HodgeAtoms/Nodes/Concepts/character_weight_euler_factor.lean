module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped BigOperators MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Top equivariant Chern polynomial of a bundle after twisting by a scalar character. -/
@[blueprint "character_weight_euler_factor"]
def characterWeightEulerFactor {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (d : ℕ) (χ : ULift.{u} (Fin r) →₀ ℤ) : equivariantOperationalChowRing X := by
  let w : equivariantOperationalChowRing X :=
    (equivariantChowCoefficientMap (k := k) (r := r) X)
      (equivariantChowCharacterGenerator.{u} (r := r) χ)
  let c (j : ℕ) : equivariantOperationalChowRing X :=
    (equivariantChowHomogeneousOperation (k := k) (r := r) X (j : ℤ))
      (equivariantChowChernClass (k := k) (r := r) X V j)
  exact (Finset.range (d + 1)).sum (fun j => c j * w ^ (d - j))

end HodgeAtoms.Stack
