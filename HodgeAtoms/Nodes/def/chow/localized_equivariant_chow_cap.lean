module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_coefficient

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "CHT" X:max => (equivariantChowTotalModule X : Type _)
/-- An operational class commutes with cap by coefficients pulled back from the
equivariant point. -/
theorem equivariantChowCap_commutes_coefficient (X : AffineEquivariantDMStack k r)
    (c : equivariantOperationalChowRing X) (a : EquivariantChowCoefficients.{u} r) (x : CHT X) :
    equivariantOpCap X c (equivariantOpCap X (equivariantChowCoefficientMap X a) x) =
      equivariantOpCap X (equivariantChowCoefficientMap X a) (equivariantOpCap X c x) :=
  equivariantOpCap_commute_coefficient X c a x

/-- Cap by an operational class after inverting the nonzero torus characters. -/
@[blueprint "localized_equivariant_chow_cap"]
def localizedEquivariantChowCap (X : AffineEquivariantDMStack k r)
    (c : equivariantOperationalChowRing X) :
    LocalizedEquivariantChow X →ₗ[Localization (equivariantChowDenominators.{u} r)]
      LocalizedEquivariantChow X := by
  letI := Module.compHom (CHT X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  let cap : CHT X →ₗ[EquivariantChowCoefficients.{u} r] CHT X :=
    { toFun := equivariantOpCap X c
      map_add' := (equivariantOpCap X c).map_add
      map_smul' := equivariantChowCap_commutes_coefficient X c }
  exact LocalizedEquivariantChow.baseChange X X cap

end HodgeAtoms.Stack
