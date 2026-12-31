module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The weight factors of the graded bundle equivariant Euler class, as an explicit product over
the sorted list of weights. -/
theorem gradedBundleEquivariantEulerClass_list_prod
    (Y : SmoothProjectiveComplexVariety) (W : Finset ℤ)
    (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    gradedBundleEquivariantEulerClass Y W V =
      ((((Finset.univ : Finset W).sort (· ≤ ·)).map (fun α =>
        let r := (V α).rank (genericPoint Y.scheme)
        let V' : FiniteLocallyFreeSheaf.FixedRank Y.over.left r :=
          ⟨V α, isConstantRank_rank_genericPoint (V α)⟩
        let c := (algebraicBundleSingularChernCharacter Y.over r V' ℂ).1
        ∑ i ∈ Finset.range (r + 1),
          LaurentPolynomial.C ((((α : ℤ) : ℂ) ^ (r - i)) •
            (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i) (c i) :
                OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) *
            LaurentPolynomial.T ((r - i : ℕ) : ℤ)))).prod := by
  rfl

/-- The weight-one equivariant Euler class of a single bundle `V` is the single
weight-one factor: `∑ i, c_i(V) λ^(rank V - i)` as a Laurent polynomial. -/
theorem gradedBundleEquivariantEulerClass_singleton_one
    (Y : SmoothProjectiveComplexVariety) (V : FiniteLocallyFreeSheaf Y.scheme) :
    gradedBundleEquivariantEulerClass Y {1} (fun _ => V)
      = ∑ i ∈ Finset.range (V.rank (genericPoint Y.scheme) + 1),
        LaurentPolynomial.C
          ((((1 : ℤ) : ℂ) ^ (V.rank (genericPoint Y.scheme) - i)) •
            (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint Y.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
              (2 * i)
              ((algebraicBundleSingularChernCharacter Y.over
                (V.rank (genericPoint Y.scheme))
                ⟨V, isConstantRank_rank_genericPoint V⟩ ℂ).1 i) :
                OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) *
          LaurentPolynomial.T ((V.rank (genericPoint Y.scheme) - i : ℕ) : ℤ) := by
  have huniv : (Finset.univ : Finset {x // x ∈ ({1} : Finset ℤ)})
      = {⟨1, Finset.mem_singleton_self 1⟩} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp x.2)
  unfold gradedBundleEquivariantEulerClass
  rw [huniv, Finset.sort_singleton]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

end HodgeAtoms
