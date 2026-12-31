module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.index_rank
public import Mathlib.Algebra.Polynomial.Laurent
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped LaurentPolynomial

namespace HodgeAtoms

variable {Y : SmoothProjectiveComplexVariety}

/-- The factor `∏_α (α λ)^{-R_α} ∈ ℚ[λ, λ⁻¹]`, where `R_α = rank V_α + c₁(V_α)·β` is the rank of
the index `Rπ_* f^* V_α` on the stack of genus-zero stable maps of class `β`. -/
@[blueprint "inverse_euler_rank_factor"]
def inverseEulerRankFactor
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (V : W → FiniteLocallyFreeSheaf Y.scheme) : ℚ[T;T⁻¹] :=
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.over.hom := hd.choose_spec
  let R : W → ℤ := fun α => genusZeroIndexRank Y.over hd.choose (V α) β
  LaurentPolynomial.C (∏ α : W, ((α : ℤ) : ℚ) ^ (-R α)) * LaurentPolynomial.T (-∑ α : W, R α)

end HodgeAtoms
