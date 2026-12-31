module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
public import Mathlib.LinearAlgebra.TensorProduct.Lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api

public noncomputable section

namespace HodgeAtoms.Stack

universe u v

variable {r : ℕ} {A : Type v} [CommRing A] [Algebra ℚ A]

/-- Extend a character substitution to the localized equivariant Chow
coefficient ring. In the Borel comparison the character values are the
first Chern forms in the chosen torus parameters. -/
@[blueprint "localized_chow_character_substitution"]
def localizedChowCharacterSubstitution
    (weights : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) →ₗ[ℤ] A)
    (hweights : ∀ χ ≠ 0, IsUnit (weights χ)) :
    Localization (equivariantChowDenominators.{u} r) →ₐ[ℚ] A := by
  let coefficients : EquivariantChowCoefficients.{u} r →ₐ[ℚ] A := SymmetricAlgebra.lift (weights.liftBaseChange ℚ)
  apply IsLocalization.liftAlgHom (M := equivariantChowDenominators.{u} r) (f := coefficients)
  rintro ⟨d, hd⟩
  rw [equivariantChowDenominators_eq] at hd
  refine Submonoid.closure_induction (motive := fun x _ => IsUnit (coefficients x)) ?_ ?_ ?_ hd
  · rintro _ ⟨χ, hχ, rfl⟩
    simpa [coefficients, equivariantChowCharacterGenerator_eq] using hweights χ hχ
  · rw [map_one]
    exact isUnit_one
  · intro x y _ _ hx hy
    rw [map_mul]
    exact hx.mul hy

/-- The extension sends a Chow character generator to its assigned value. -/
theorem localizedChowCharacterSubstitution_character
    (weights : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) →ₗ[ℤ] A)
    (hweights : ∀ χ ≠ 0, IsUnit (weights χ))
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    localizedChowCharacterSubstitution weights hweights
      (algebraMap (EquivariantChowCoefficients.{u} r) (Localization (equivariantChowDenominators.{u} r))
        (equivariantChowCharacterGenerator χ)) = weights χ := by
  simp [localizedChowCharacterSubstitution, equivariantChowCharacterGenerator_eq]

end HodgeAtoms.Stack
