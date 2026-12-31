module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic

/-!
# Negative and positive circuit centers

For a circuit `σ` with primitive projected generators `vᵢ` and the normalised relation
`Σ rᵢ vᵢ = 0`, the negative center `Ctr₋(σ) = Σ_{rᵢ<0} vᵢ` and the positive center
`Ctr₊(σ) = Σ_{rᵢ>0} vᵢ` in the lattice `(K.rays c → ℤ)`, as a pair.
(Abramovich, Matsuki, Rashid, Definition 5.6.)
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- The negative and positive circuit centers of a circuit `σ` with primitive generators
`vᵢ` and relation coefficients `rᵢ`, as a lattice pair
`(Ctr₋(σ), Ctr₊(σ)) = (Σ_{rᵢ<0} vᵢ, Σ_{rᵢ>0} vᵢ)`. -/
noncomputable def ConeComplex.Cobordism.circuitCenters {K : ConeComplex.{u}} (c : K.Cell)
    (σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) [Fintype (ToricRay σ)] [DecidableEq (ToricRay σ)]
    (v : ToricRay σ → (K.rays c → ℤ)) (r : ToricRay σ → ℝ) :
    ((K.rays c → ℤ) × (K.rays c → ℤ)) :=
  (∑ i : ToricRay σ, if r i < 0 then v i else 0,
   ∑ i : ToricRay σ, if 0 < r i then v i else 0)

end HodgeAtoms
