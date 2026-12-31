module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- A genuine graded bundle has a polynomial equivariant Euler class. -/
theorem bigJFixed_euler_polynomial (Y : SmoothProjectiveComplexVariety) (W : Finset ℤ)
    (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    ∃ e : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
      e.toLaurent = gradedBundleEquivariantEulerClass Y W V := by
  refine ⟨
      ((((Finset.univ : Finset W).sort (· ≤ ·)).map (fun α =>
        let r := (V α).rank (genericPoint Y.scheme)
        let V' : FiniteLocallyFreeSheaf.FixedRank Y.over.left r :=
          ⟨V α, isConstantRank_rank_genericPoint (V α)⟩
        let c := (algebraicBundleSingularChernCharacter Y.over r V' ℂ).1
        ∑ i ∈ Finset.range (r + 1),
          Polynomial.C ((((α : ℤ) : ℂ) ^ (r - i)) •
            (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i) (c i) :
                OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) *
            Polynomial.X ^ (r - i)))).prod, ?_⟩
  rw [gradedBundleEquivariantEulerClass_list_prod, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_sum, Polynomial.toLaurent_C_mul_X_pow]

end HodgeAtoms
