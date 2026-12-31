module

public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.delta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_bridge
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import Mathlib.Data.Finsupp.SMul

/-!
# Basis form of the ordinary divisor equation for the fundamental solution (Step B6)

Combines the ordinary divisor equation `genusZeroFundamentalSolution_divisor_of_cor` with the
ordinary bulk quantum differential equation `bulkQDEOrdinaryTRRBridge` to supply the `hS`
hypothesis of the Novikov connection algebra step.
-/

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators

public noncomputable section

namespace HodgeAtoms

/-- Basis form of the ordinary divisor equation for the genus-zero fundamental solution
(Step B6): `E d • M_a d m (r + 1) = T(Sξ a) d m (-r) - X * M_a d m r`, where `Sξ` is the
basis expansion of the `ξ`-weighted ordinary product coefficients `prodOrd`. -/
theorem genusZeroFundamentalSolution_divisor_basis_form
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool) (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (ω : AmpleRealDivisorClass Y.scheme)
    (ξ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (E : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hString : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        d ≠ 0 ∨ 2 ≤ xs.length →
        cor d (k + 1) (1 :: xs) = cor d k xs ∧ cor d 0 (1 :: xs) = 0)
    (hDivisor : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
        (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        d ≠ 0 ∨ 2 ≤ xs.length →
        ∀ y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
          cor d k (DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ :: xs) y =
            E d * cor d k xs y +
              (if k = 0 then 0 else cor d (k - 1) xs (DirectSum.of
                (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ * y)))
    (hZero : (∀ (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        cor 0 0 [u, v] y = B (u * v) y) ∧
      (∀ (k : ℕ) (u v y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        cor 0 (k + 1) [u, v] y = 0))
    (hCentral : ∀ (u v : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        B (DirectSum.of
          (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ * u) v =
          B u (DirectSum.of
            (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 ξ * v))
    (a : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : Fin N →₀ ℕ) (r : ℕ) :
    letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    let X : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      DirectSum.of
        (fun s : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s)) 2 ξ
    let prodOrd : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ → Bool →
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →
        effectiveNumericalCurveClasses Y.structureMap → (Fin N →₀ ℕ) →
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      fun x xOdd y dd mm =>
        (((-1 : ℤ) ^ (if xOdd then TauCeti.oddDegree (fun u => if odd u then (1 : ZMod 2) else 0) mm
          else 0)) •
          B.symm (descendantBulkCoefficient odd mm (fun word =>
            cor dd 0 (x :: (gradedSign
                (fun k => Odd k ∧ Odd (TauCeti.oddDegree (fun u => if odd u then (1 : ZMod 2) else 0) mm))
                y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b)))))
    let Sξ : Fin N → effectiveNumericalCurveClasses Y.structureMap → (Fin N →₀ ℕ) → (Fin N →₀ ℂ) :=
      fun o dd mm => b.repr (∑ i : Fin N, b.repr X i • prodOrd (b i) (odd i) (b o) dd mm)
    E d • genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m (r + 1) =
      fundamentalSolutionTangentCoefficient B b odd cor b odd
        (fun dd mm => (Sξ a dd mm).mapDomain (fun o : Fin N => ((o, 0) : Fin N × ℕ)))
        d m (-(r : ℤ)) -
      X * genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m r := by
  classical
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  extract_lets X prodOrd Sξ
  let pOrd : Fin N → effectiveNumericalCurveClasses Y.structureMap →
      (Fin N →₀ ℕ) → ((Fin N × ℕ) →₀ ℂ) :=
    fun i dd mm => (b.repr (prodOrd (b i) (odd i) (b a) dd mm)).mapDomain
      (fun o : Fin N => ((o, 0) : Fin N × ℕ))
  have hp : (fun dd mm => (Sξ a dd mm).mapDomain (fun o : Fin N => ((o, 0) : Fin N × ℕ))) =
      ∑ i : Fin N, b.repr X i • pOrd i := by
    funext dd mm
    simp only [Sξ, pOrd, map_sum, map_smul, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul,
      Finset.sum_apply, Pi.smul_apply]
  have hT :
      fundamentalSolutionTangentCoefficient B b odd cor b odd
          (fun dd mm => (Sξ a dd mm).mapDomain (fun o : Fin N => ((o, 0) : Fin N × ℕ)))
          d m (-(r : ℤ)) =
        E d • genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m (r + 1) +
          X * genusZeroFundamentalSolution B b odd cor (b a) (odd a) d m r := by
    rw [hp, fundamentalSolutionTangentCoefficient_sum]
    have hqde : ∀ i : Fin N,
        fundamentalSolutionTangentCoefficient B b odd cor b odd (b.repr X i • pOrd i) d m (-(r : ℤ)) =
          b.repr X i •
            (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ) •
              genusZeroFundamentalSolution B b odd cor (b a) (odd a) d
                (m + Finsupp.single i 1) (r + 1)) := by
      intro i
      rw [fundamentalSolutionTangentCoefficient_smul]
      congr 1
      exact (bulkQDEOrdinaryTRRBridge Y b deg odd hodd hb B cor hIn ω i a d m r).symm
    rw [Finset.sum_congr rfl (fun i _ => hqde i)]
    exact genusZeroFundamentalSolution_divisor_of_cor Y b deg odd hodd hb B cor hIn ω ξ E
      hString hDivisor hZero hCentral a d m r
  exact eq_sub_of_add_eq hT.symm

end HodgeAtoms
