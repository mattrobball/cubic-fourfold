module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.Module
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
public import TauCeti.RingTheory.RegularLocalRing.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}



-- The Z-module structure on Additive (TauCeti.SplitTorus.characterGroup σ) is the
-- library instance Finsupp.module (characterGroup is Multiplicative (σ →₀ ℤ));
-- the canonical AddCommGroup.toIntModule gives the same structure from the
-- AddCommGroup instance above. No local Module ℤ instance is kept.







/-- Localize operational Chow groups by extending scalars along the character localization. -/
def LocalizedEquivariantOperationalChow (X : AffineEquivariantDMStack k r) : Type (u + 2) :=
  letI := Module.compHom (equivariantOperationalChowRing X) (equivariantChowCoefficientMap X).toRingHom
  Localization (equivariantChowDenominators.{u} r)
    ⊗[EquivariantChowCoefficients.{u} r] equivariantOperationalChowRing X


end HodgeAtoms.Stack
