module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- If a divisor becomes zero in complex cohomology, any numerical degree on
which its stated pairing is nonzero contributes no fundamental solution terms. -/
theorem basisSolution_of_zero_divisor {N : ℕ} (b : Module.Basis (Fin N) ℂ HC) (deg : Fin N → ℕ)
    (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC)
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC)
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (hρ : (toC (DirectSum.of _ 2 ρ) : HC) = 0)
    (δ : effectiveNumericalCurveClasses Y.structureMap → ℚ)
    (hδ : ∀ d, ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = δ d)
    (hδ0 : δ 0 = 0) (t : Fin N)
    (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (j : ℕ)
    (hne : (δ d : ℂ) ≠ 0) :
    basisSolution Y B cor b deg t (d, P) j = 0 := by
  have hd : d ≠ 0 := fun h => hne (by rw [h, hδ0, Rat.cast_zero])
  have hdp : ¬ (d = 0 ∧ P = 0) := fun h => hd h.1
  obtain _ | k := j
  · rw [basisSolution_zero, ite_eq_right hdp]
  have hc (l : List HC) : cor d k l = 0 := by
    have hz : cor d k (0 :: l) = 0 := by
      obtain ⟨M, hM⟩ := hIn.2.1 d k (l.length + 1)
      let xs : Fin (l.length + 1) → HC := Fin.cons 0 l.get
      have he : List.ofFn xs = 0 :: l := by rw [show xs = Fin.cons 0 l.get from rfl,
        List.ofFn_cons, List.ofFn_get]
      rw [← he, ← hM xs]
      exact M.map_coord_zero 0 (by simp [xs])
    refine LinearMap.ext fun y => ?_
    have he := cor_divisor Y B cor hIn ρ d (δ d) (hδ d) k l (Or.inl hd) y
    rw [hρ, hz, LinearMap.zero_apply, zero_mul, map_zero, ite_self, add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hne
  rw [basisSolution_def, genusZeroFundamentalSolution_succ, ite_eq_right hdp]
  simp only [hc, descendantBulkCoefficient_zero, map_zero, smul_zero]

end HodgeAtoms
