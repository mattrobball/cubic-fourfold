module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
import all TauCeti.AlgebraicTopology.SimplicialSet.Shuffle

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- The cone point: both components of `SSet.stdSimplex.prodCone z` at vertex `0` are `0`. -/
@[blueprint "HodgeAtoms.prodCone_zero"]
theorem prodCone_zero {a b m : ℕ} (z : ((Δ[a] : SSet.{0}) ⊗ Δ[b]) _⦋m⦌) :
    (SSet.stdSimplex.prodCone z).1 0 = 0 ∧ (SSet.stdSimplex.prodCone z).2 0 = 0 := by
  simp [SSet.stdSimplex.prodCone]

end HodgeAtoms
