module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.signed_coordinate_contraction.single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.z_bulk_series_parity_and_include
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.operations.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.include_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_profile

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.signed_series_coefficient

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
local notation "Λ" => novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
local notation "nvPieces" => actualNovikovPieces Y A hA
local notation "δ" => (fun i => 2 - (deg i : ℤ))
local notation "ε" => (fun i => (deg i : ZMod 2))
local notation "laws" => actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit
local notation "eqR" => actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit
local notation "κ" => actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit

local notation "Q" => quantumDModule Y A hA L φ deg hφ hunit
local notation "S" => actualZBulkSeriesRing Y A hA L φ deg hφ hunit

local notation "J" => Fin (L + 1)

attribute [local irreducible] novikovRing zBulkSeriesRing zBulkSeriesOperations quantumProduct

/-- On two basis vectors, the signed contraction includes the ordinary product. -/
theorem quantumDModule_basis_include (i j l : J) :
    letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
    let read : (Q).1 → S := fun a =>
      (actualZBulkSeriesRing_eq_quantumDModule_fst Y A hA L φ deg hφ hunit).symm ▸ a
    let T := (zBulkSeriesRing (R := Λ) nvPieces δ ε laws.1 laws.2).1.1
    ∃ a : (signedSeriesRingData (R := Λ) nvPieces δ ε laws.1 laws.2).1,
      (Eq.rec (motive := fun (U : RingCat) _ => (U : Type))
        (read ((Q).2.1 (Pi.single i 1) (Pi.single j 1) l)) eqR : T) =
        (zBulkSeriesOperations (R := Λ) nvPieces δ ε laws.1 laws.2).1 a ∧
      ∀ (w : ℤ) (m : J →₀ ℕ) (hm : ∀ t, ε t = 1 → m t ≤ 1)
        (d : effectiveNumericalCurveClasses Y.structureMap),
        (signedSeriesCoefficient (R := Λ) nvPieces δ ε laws.1 laws.2 a w ⟨m, hm⟩).1.coeff d =
          numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
            ((quantumProduct Y A hA L φ deg hφ hunit).1 (Pi.single i 1) (Pi.single j 1) l)
            w ⟨m, hm⟩ d := by
  let _ := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  intro read T
  let ops := zBulkSeriesOperations (R := Λ) nvPieces δ ε laws.1 laws.2
  let K : J → J → J → T := fun a b r => ops.1
    ((quantumProduct Y A hA L φ deg hφ hunit).1 (Pi.single a 1) (Pi.single b 1) r)
  have he : (Eq.rec (motive := fun (U : RingCat) _ => (U : Type)) (read ((Q).2.1 (Pi.single i 1) (Pi.single j 1) l)) eqR : T) = K i j l := by
    change signedCoordinateContraction (fun a => ops.2.2.2 (ε a)) K
      (Pi.single i 1) (Pi.single j 1) l = _
    have h1 : ops.2.2.2 (ε i) 1 = 1 :=
      (zBulkSeriesOperations_twist_laws (R := Λ) nvPieces δ ε laws.1 laws.2).2.1 _
    rw [signedCoordinateContraction_single, h1, one_mul, one_mul]
  refine ⟨((quantumProduct Y A hA L φ deg hφ hunit).1 (Pi.single i 1) (Pi.single j 1) l), he, ?_⟩
  intro w m hm d
  rfl

end HodgeAtoms
