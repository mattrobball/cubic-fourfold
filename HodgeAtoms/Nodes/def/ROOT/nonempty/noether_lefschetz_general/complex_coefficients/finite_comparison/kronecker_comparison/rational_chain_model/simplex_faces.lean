module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

public section

open Convexity

open Simplicial CategoryTheory

universe u

namespace HodgeAtoms

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.kronecker_comparison.rational_chain_model.simplex_faces"]
theorem simplexFaceModel (T : Type u) [TopologicalSpace T] (n : ℕ)
    (i : Fin (n + 2)) :
    ∃ d : C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 2))),
      (∀ σ : C(Convexity.StdSimplex ℝ (Fin (n + 2)), T),
        (TopCat.toSSetObjEquiv (TopCat.of T) (.op (SimplexCategory.mk n)))
          ((TopCat.toSSet.obj (TopCat.of T)).δ i
            ((TopCat.toSSetObjEquiv (TopCat.of T)
              (.op (SimplexCategory.mk (n + 1)))).symm σ)) = σ.comp d) ∧
      (∀ z, ((d z).weights : Fin (n + 2) → ℝ) i = 0) ∧
      (∀ z (j : Fin (n + 1)),
        ((d z).weights : Fin (n + 2) → ℝ) (i.succAbove j) = z.weights j) ∧
      d = ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩ := by
  let d : C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 2))) :=
    ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro σ
    ext z
    exact TopCat.toSSetObjEquiv_δ_apply
      ((TopCat.toSSetObjEquiv (TopCat.of T)
        (.op (SimplexCategory.mk (n + 1)))).symm σ) i z
  · intro z
    simp [d, Convexity.StdSimplex.weights_map, Finsupp.mapDomain]
  · intro z j
    exact Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective z.weights j
  · rfl

end HodgeAtoms
