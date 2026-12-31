module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.novikov_numerical_character_derivation


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.operations.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

variable
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (w : ℤ)
    (m : (ℕ × effectiveNumericalCurveClasses Y.structureMap) ×
      (({i : Fin (L + 1) // Even (deg i)} →₀ ℕ) × Finset {i : Fin (L + 1) // Odd (deg i)}))
    (x : actualZBulkSeriesRing Y A hA L φ deg hφ hunit)

local notation "Λ" => novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
local notation "nvPieces" => actualNovikovPieces Y A hA
local notation "δ" => (fun i => 2 - (deg i : ℤ))
local notation "ε" => (fun i => (deg i : ZMod 2))
local notation "laws" => actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit
local notation "eqR" => actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit
local notation "κ" => actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit

/-- The coefficient derivation multiplies each curve component by its numerical character. -/
theorem actualZBulkSignedNovikovCoefficient_coeffDeriv
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let D := (novikovNumericalCharacterDerivation Y A hA ξ).choose
    ∀ hD : ∀ (v : ℤ) (a : Λ), a ∈ nvPieces v → D a ∈ nvPieces v,
      κ w m (Eq.rec (motive := fun (U : RingCat) _ => (U : Type))
        ((zBulkSeriesRing (R := Λ) nvPieces δ ε laws.1 laws.2).2.2.1
        D hD (eqR ▸ x)) (eqR).symm) =
        Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 ξ m.1.2.1 *
          κ w m x := by
  let _ := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  intro D hD
  rw [actualZBulkSignedNovikovCoefficient_read, actualZBulkSignedNovikovCoefficient_read]
  have cancel (U V : RingCat) (e : U = V) (a : V) : (e ▸ (e.symm ▸ a : U) : V) = a := by
    subst e
    rfl
  rw [cancel _ _ eqR]
  exact (novikovNumericalCharacterDerivation Y A hA ξ).choose_spec
    (zBulkSeriesCoefficient (R := Λ) nvPieces δ ε laws.1 laws.2 w
      (zBulkSignedExponent deg m) (zBulkSignedExponent_admissible deg m) (eqR ▸ x)) m.1.2

end HodgeAtoms
