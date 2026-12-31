module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form

public section

open CategoryTheory AlgebraicTopology MonoidalCategory

namespace HodgeAtoms

/-- Evaluate the Lefschetz form: `B(x, y)` is the mixed Kronecker pairing of
`ω^(N-2) ∪ (x ∪ y)` with the rational homology class `c`. -/
theorem liebermanLefschetzForm_apply (K : Type) [Field K] [Algebra ℚ K] (T : TopCat.{0})
    (N : ℕ) (hN : 2 ≤ N)
    (ω : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2)
    (c : Singular.Homology ℚ T (2 * N))
    (x y : T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) :
    liebermanLefschetzForm K T N hN ω c x y =
      mixedKroneckerPairing K T (2 * N)
        (T.singularCup K (MonoidalCategory.leftUnitor (ModuleCat.of K K)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of K K)).hom (2 * (N - 2)) 4 (2 * N)
          (by omega) ((singularCohomologyCupPower T ω).1 (N - 2))
          (T.singularCup K (MonoidalCategory.leftUnitor (ModuleCat.of K K)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of K K)).hom 2 2 4 rfl x y)) c := by
  dsimp only [liebermanLefschetzForm]
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.applyₗ'_apply_apply]

end HodgeAtoms
