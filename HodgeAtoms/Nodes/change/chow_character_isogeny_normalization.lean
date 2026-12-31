module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_chow_character_substitution
public import HodgeAtoms.Nodes.«def».iritani.homogeneous_parameter_translation

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Torus(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
local notation "A" => HodgeAtoms.HomogeneousParameterLocalization ℂ

/-- The character substitution for a reparametrized torus is normalized by
requiring that each pulled-back coordinate character retain its original
Borel parameter. The finite-index pullback on character lattices determines
the rational weights of the remaining characters. -/
@[blueprint "chow_character_isogeny_normalization"]
def ChowCharacterIsogenyNormalization {r : ℕ}
    (σ : Torus(r) ⟶ Torus(r)) (coordinate : Fin r → Bool)
    (coefficients : Localization (equivariantChowDenominators.{0} r) →+* A) : Prop :=
  ∀ (j : Fin r) (χ : ULift.{0} (Fin r) →₀ ℤ),
    TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ =
      σ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (ULift.up j) 1) →
    coefficients
      (algebraMap (EquivariantChowCoefficients.{0} r) (Localization (equivariantChowDenominators.{0} r))
        (equivariantChowCharacterGenerator χ)) =
      algebraMap (MvPolynomial Bool ℂ) A (MvPolynomial.X (coordinate j))

end HodgeAtoms.Stack
