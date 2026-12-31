module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.spec
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.constant_loops_span
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import Mathlib.Algebra.DirectSum.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
variable {J : Type} [LinearOrder J] (degree : J → ℕ)
  (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
  (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : J →₀ ℕ)

/-- Two localized linear endomorphisms satisfying the same equivariant fundamental solution
coefficient specification coincide: on constant loops of homogeneous Borel classes both are
fixed by the descendant expansion at infinity (its coefficients do not depend on the
endomorphism), every Borel class is a finite sum of homogeneous ones, and the localized loop
module is generated over the homogeneous parameter localization by constant loops. -/
theorem equivariantFundamentalSolutionCoefficientSpec_unique
    (K K' : (LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) →ₗ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ)
    (hK : EquivariantFundamentalSolutionCoefficientSpec Y degree bulk d m K)
    (hK' : EquivariantFundamentalSolutionCoefficientSpec Y degree bulk d m K') :
    K = K' := by
  classical
  have hiffK := equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk d m K
  have hiffK' := equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk d m K'
  obtain ⟨⟨B, cor, hB⟩, hK3⟩ := Iff.mp hiffK hK
  obtain ⟨⟨_, _, _⟩, hK3'⟩ := Iff.mp hiffK' hK'
  have hconst : ∀ (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (n : ℕ),
      (∀ q ≠ n, a q = 0) →
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) =
        K' ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) := by
    intro a n hn
    exact borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint Y.over) ℂ
      (hK3 B cor hB a n hn) (hK3' B cor hB a n hn)
  have hgen : ∀ a : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) =
        K' ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) := by
    intro a
    have h1 : ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          Polynomial.C a)
        = ∑ q ∈ a.support,
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            Polynomial.C (DirectSum.of _ q (a q))) := by
      conv_lhs => rw [← DirectSum.sum_support_of a]
      rw [map_sum, TensorProduct.tmul_sum]
    rw [h1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact hconst (DirectSum.of _ q (a q)) q (fun j hj => DirectSum.of_eq_of_ne q j _ hj)
  apply LinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul l p =>
      have hl : l ⊗ₜ[MvPolynomial Bool ℂ] p = l •
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hl, map_smul, map_smul]
      congr 1
      rw [one_tmul_eq_sum_smul_constant, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]
      congr 1
      exact hgen (p.coeff i)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end HodgeAtoms
