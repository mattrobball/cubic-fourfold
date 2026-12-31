module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
import all HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.connection_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.constant.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module.api

public section

namespace HodgeAtoms

open HodgeAtoms.EquivariantConnection

open scoped Classical in
/-- The quantum product of a homogeneous class of even degree with a constant
coefficient family is the constant polynomial of the product coefficient: the change of
variables to the loop variable of the quantum connection does not create positive powers
of `z` from a constant section. -/
theorem star_constant_family (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {D J : Type} [LinearOrder J] [AddMonoid D] [Finset.HasAntidiagonal D]
    {A : Type} [CommRing A] [Algebra ℚ A] [Module A (BorelCohomologyRing F ℂ)]
    (pairing : BorelCohomologyRing F ℂ ≃ₗ[A] Module.Dual A (BorelCohomologyRing F ℂ))
    (bulkDeg : J → ℕ)
    (bulk : ∀ j, (borelCohomology (ModuleCat.of ℂ ℂ) F (bulkDeg j) : Type))
    (correlator : D → ℕ → List (BorelCohomologyRing F ℂ) → Module.Dual A (BorelCohomologyRing F ℂ))
    (aDeg : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) F aDeg : Type))
    (c : BorelCohomologyRing F ℂ) (d : D) (m : J →₀ ℕ)
    (hak : decide (Odd aDeg) = false) :
    EquivariantConnection.star pairing bulkDeg bulk correlator aDeg a
      (fun e n => if e = 0 ∧ n = 0 then Polynomial.C c else 0) d m =
      Polynomial.C (EquivariantConnection.gradedProductCoefficient pairing
        (fun j => decide (Odd (bulkDeg j)))
        (fun j => DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
          (bulkDeg j) (bulk j))
        correlator false
        (DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a)
        c d m) := by
  classical
  show gradedStar pairing (fun j => decide (Odd (bulkDeg j)))
      (fun j => DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type))
        (bulkDeg j) (bulk j))
      correlator (decide (Odd aDeg))
      (DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a)
      (fun e n => if e = 0 ∧ n = 0 then Polynomial.C c else 0) d m = _
  rw [hak]
  exact gradedStar_constant pairing (fun j => decide (Odd (bulkDeg j))) _ correlator
    (DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F t : Type)) aDeg a) c d m

end HodgeAtoms
