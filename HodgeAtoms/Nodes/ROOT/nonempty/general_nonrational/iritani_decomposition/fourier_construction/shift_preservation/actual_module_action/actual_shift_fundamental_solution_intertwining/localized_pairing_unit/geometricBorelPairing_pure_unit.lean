module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.pairing_bijective.constant_term
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Nodes.change.geometricBorelDescendantValuePure

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- For a pure-degree equivariant class `x` of degree `k` at most twice the complex dimension
of `Y`, the polynomial of the degree-zero three-point integral with insertions `x`, `1`, `1`
vanishes below the top degree and is the constant Poincaré pairing with the unit at the top
degree. -/
@[blueprint "HodgeAtoms.geometricBorelPairing_pure_unit"]
theorem geometricBorelPairing_pure_unit (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (x : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (p : Polynomial ℂ)
    (h : IsGeometricBorelDescendantValue Y 3 0 ![x, 1, 1] (fun _ => 0) p)
    (k : ℕ) (hk : k ≤ 2 * TopologicalSpace.dim Y.over.left)
    (hx : ∀ j, j ≠ k → x j = 0) :
    p = if k = 2 * TopologicalSpace.dim Y.over.left then
      Polynomial.C (ordinaryPoincarePairing Y (borelGlobalRes (ComplexPoint Y.over) x)
        (borelGlobalRes (ComplexPoint Y.over) 1))
    else 0 := by
  have hins : ∀ (i : Fin 3) (j : ℕ),
      (![x, 1, 1] : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ) i j ≠ 0 →
      j = (![k, 0, 0] : Fin 3 → ℕ) i := by
    intro i j hj
    fin_cases i
    · simp at hj ⊢
      by_contra hne
      exact hj (hx j hne)
    · simp at hj ⊢
      by_contra hne
      apply hj
      rw [DirectSum.one_def]
      exact DirectSum.of_eq_of_ne 0 j GradedMonoid.GOne.one hne
    · simp at hj ⊢
      by_contra hne
      apply hj
      rw [DirectSum.one_def]
      exact DirectSum.of_eq_of_ne 0 j GradedMonoid.GOne.one hne
  have hcoeff : ∀ r : ℕ,
      2 * (r : ℤ) + 2 * (TopologicalSpace.dim Y.over.left : ℤ) ≠ (k : ℤ) → p.coeff r = 0 := by
    intro r hr
    let e : Fin 3 → ℕ := ![k, 0, 0]
    let ψ : Fin 3 → ℕ := fun _ => 0
    have hins' : ∀ (i : Fin 3) (j : ℕ),
        (![x, 1, 1] : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ) i j ≠ 0 →
        j = e i := by
      simpa only [e] using hins
    refine geometricBorelDescendantValue_coeff_eq_zero_of_ne Y 0 e ψ p h hins' r ?_
    have hsum : (∑ i : Fin 3, ((e i : ℤ) + 2 * (ψ i : ℤ))) = (k : ℤ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [e, ψ]
    rw [hsum, show novikovCurveDegree Y 0 = 0 from map_zero (novikovCurveDegree Y)]
    norm_num
    omega
  by_cases htop : k = 2 * TopologicalSpace.dim Y.over.left
  · rw [if_pos htop]
    apply Polynomial.ext
    intro r
    rw [Polynomial.coeff_C]
    by_cases hr : r = 0
    · subst hr
      simp [geometricBorelPairing_constantTerm Y x 1 p h]
    · rw [if_neg hr]
      apply hcoeff r
      have hrpos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hr
      rw [htop]
      push_cast
      omega
  · rw [if_neg htop]
    apply Polynomial.ext
    intro r
    rw [Polynomial.coeff_zero]
    apply hcoeff r
    have hlt : (k : ℤ) < 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
      have hk' : (k : ℤ) ≤ 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
        exact_mod_cast hk
      have hkne : (k : ℤ) ≠ 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
        intro h
        apply htop
        exact_mod_cast h
      omega
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    omega

end HodgeAtoms
