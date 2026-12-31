module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center_centers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center_centers

/-!
# API for circuit centers

The unfolding equation of the circuit centers pair.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- The circuit centers pair unfolds to the two lattice sums. -/
theorem ConeComplex.Cobordism.circuitCenters_def {K : ConeComplex.{u}} (c : K.Cell)
    (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) [Fintype (ToricRay σ)] [DecidableEq (ToricRay σ)]
    (v : ToricRay σ → (K.rays c → ℤ)) (r : ToricRay σ → ℝ) :
    ConeComplex.Cobordism.circuitCenters (K := K) c σ v r =
    (∑ i : ToricRay σ, if r i < 0 then v i else 0,
     ∑ i : ToricRay σ, if 0 < r i then v i else 0) := by rfl

end HodgeAtoms
