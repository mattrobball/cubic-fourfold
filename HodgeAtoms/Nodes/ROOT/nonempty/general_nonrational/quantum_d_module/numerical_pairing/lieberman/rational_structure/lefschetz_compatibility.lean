module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_form
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change

public section

open AlgebraicTopology CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The degree-two Lefschetz form with a rational homology input commutes with changing all three
cohomology classes from rational to complex coefficients. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.lefschetz_compatibility"]
theorem liebermanRationalStructureLefschetzCompatibility (T : TopCat.{0}) (N : ℕ)
    (hN : 2 ≤ N)
    (w x y : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (c : Singular.Homology ℚ T (2 * N)) :
    liebermanLefschetzForm ℂ T N hN (rationalToComplexCohomology T 2 w) c
        (rationalToComplexCohomology T 2 x) (rationalToComplexCohomology T 2 y) =
      (liebermanLefschetzForm ℚ T N hN w c x y : ℂ) := by
  have hCup : ∀ (p q n : ℕ) (h : p + q = n)
      (u : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (v : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q),
      rationalToComplexCohomology T n (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom p q n h u v) =
        T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q n h (rationalToComplexCohomology T p u) (rationalToComplexCohomology T q v) := by
    rintro p q _ rfl u v
    exact singularCoefficientChange_cup T (algebraMap ℚ ℂ) p q u v
  have hPow : ∀ (u : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
      (k : ℕ),
      rationalToComplexCohomology T (2 * k) ((singularCohomologyCupPower T u).1 k) =
        (singularCohomologyCupPower T (rationalToComplexCohomology T 2 u)).1 k := by
    intro u k
    induction k with
    | zero =>
      rw [(singularCohomologyCupPower T u).2.1, (singularCohomologyCupPower T (rationalToComplexCohomology T 2 u)).2.1]
      dsimp only [Nat.mul_zero]
      erw [← TopCat.singularCohomologyZeroOne_def (k := ℚ) T, ← TopCat.singularCohomologyZeroOne_def (k := ℂ) T]
      exact ChernPairing.changeQC_zeroOne T
    | succ k ih =>
      rw [(singularCohomologyCupPower T u).2.2.1 k, (singularCohomologyCupPower T (rationalToComplexCohomology T 2 u)).2.2.1 k, hCup (2 * k) 2 (2 * (k + 1)) (by ring), ih]
  dsimp only [liebermanLefschetzForm]
  rw [← hPow w (N - 2)]
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply]
  rw [← hCup 2 2 4 rfl, ← hCup (2 * (N - 2)) 4 (2 * N) (by omega)]
  exact liebermanRationalStructurePairingCompatibility T (2 * N) _ c

end HodgeAtoms
