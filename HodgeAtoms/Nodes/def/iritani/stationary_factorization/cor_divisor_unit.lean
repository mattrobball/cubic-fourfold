module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_degree_zero
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- A rational class of degree two commutes with every class. -/
theorem commute_rational_degree_two
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)) (x : HC) :
    Commute x (toC (DirectSum.of _ 2 ρ) : HC) := by
  rw [DirectSum.map_of]
  exact ordinaryCohomologyRing_commute_of_even (ComplexPoint Y.over) even_two _ x


/-- The divisor equation written with the unit insertion. In this form it also holds in degree zero
with one further insertion. -/
theorem cor_divisor_unit (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) 
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (d : effectiveNumericalCurveClasses Y.structureMap) (δ : ℚ)
    (hδ : ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = δ)
    (hδ0 : d = 0 → δ = 0)
    (k : ℕ) (l : List HC) (hst : d ≠ 0 ∨ 1 ≤ l.length) (y : HC) :
    cor d k ((toC (DirectSum.of _ 2 ρ) : HC) :: l) y =
      (δ : ℂ) * cor d (k + 1) (1 :: l) y +
        cor d k (1 :: l) ((toC (DirectSum.of _ 2 ρ) : HC) * y) := by
  by_cases h : d ≠ 0 ∨ 2 ≤ l.length
  · rw [cor_divisor Y B cor hIn ρ d δ hδ k l h y, cor_unit Y B cor hIn d (k + 1) l h y,
      cor_unit Y B cor hIn d k l h, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
  · rw [not_or, not_not] at h
    obtain ⟨rfl, hl⟩ := h
    have hl1 : l.length = 1 := by
      rcases hst with hst | hst
      · exact absurd rfl hst
      · omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl1
    rw [cor_zero_pair Y B cor hIn, cor_zero_pair Y B cor hIn, cor_zero_pair Y B cor hIn,
      ite_eq_right (Nat.succ_ne_zero k), mul_zero, zero_add, one_mul,
      ← (commute_rational_degree_two Y ρ x).eq, pairing_mul_assoc Y B cor hIn]

end HodgeAtoms
