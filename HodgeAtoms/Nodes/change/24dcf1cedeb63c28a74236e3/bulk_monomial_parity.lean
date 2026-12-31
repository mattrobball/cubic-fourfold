module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

namespace HodgeAtoms.CountableSuperPolynomialAlgebra

variable {ι : Type} [LinearOrder ι] (d : ι → ℕ)
  (m : ({a : ι // Even (d a)} →₀ ℕ) × Finset {a : ι // Odd (d a)})

/-- The parity of a bulk monomial equals its integer degree modulo two. -/
theorem monomialBidegree_parity : ((CountableSuperPolynomialAlgebra.monomialBidegree d m).1 : ZMod 2) =
    (CountableSuperPolynomialAlgebra.monomialBidegree d m).2 := by
  classical
  have heven (a : {a : ι // Even (d a)}) : (d a : ZMod 2) = 0 := a.2.natCast_zmod_two
  have hodd (a : {a : ι // Odd (d a)}) : (d a : ZMod 2) = 1 := a.2.natCast_zmod_two
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  simp [CountableSuperPolynomialAlgebra.monomialBidegree_def, Finsupp.sum,
    Int.cast_sum, heven, hodd, htwo]

/-- The bidegree component vanishes unless its parity is the degree modulo two. -/
theorem homogeneousComponent_eq_bot_of_parity_ne (R : Type) [CommRing R]
    {ι : Type} [LinearOrder ι] (d : ι → ℕ) (w : ℤ) (p : ZMod 2)
    (h : p ≠ (w : ZMod 2)) : homogeneousComponent R d (w, p) = ⊥ := by
  classical
  apply le_antisymm ?_ bot_le
  rw [homogeneousComponent_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, rfl⟩
  have hp := monomialBidegree_parity d m
  rw [hm] at hp
  exact (h hp.symm).elim

end HodgeAtoms.CountableSuperPolynomialAlgebra
