module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_factor
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_factor
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.index_rank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped LaurentPolynomial

namespace HodgeAtoms

variable {Y : SmoothProjectiveComplexVariety}

/-- Unfolding equation for `inverseEulerRankFactor`: the Laurent polynomial
`∏_α (α λ)^{-R_α} = C (∏_α α^{-R_α}) · T (-∑_α R_α)` over `ℚ`, where
`R_α = rank V_α + c₁(V_α)·β`. -/
theorem inverseEulerRankFactor_def
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    inverseEulerRankFactor β W V =
      let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
      letI : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
      let R : W → ℤ := fun α => genusZeroIndexRank Y.over hd.choose (V α) β
      LaurentPolynomial.C (∏ α : W, ((α : ℤ) : ℚ) ^ (-R α)) *
        LaurentPolynomial.T (-∑ α : W, R α) := by
  rfl

end HodgeAtoms
