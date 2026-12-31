module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Algebra.Algebra.ZMod

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

namespace HodgeAtoms

/-- Ordinary quantum product coefficient at `τ`: for classes `x` (of parity
`xOdd`) and `y`, curve class `dd` and primary bulk monomial `mm`, the signed
descendant correlator at `ψ` power `0` of `x`, the graded sign of `y` and the
bulk word of `mm`, read back through the pairing. This is the `prodOrd` of
`bulkQDEOrdinaryTRRBridge`. -/
noncomputable def bulkProdOrd
    (Y : SmoothProjectiveComplexVariety)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (odd : Fin N → Bool)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (dd : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) :
    OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
  (((-1 : ℤ) ^ (if xOdd then TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm
    else 0)) •
    B.symm (descendantBulkCoefficient odd mm (fun word =>
      cor dd 0 (x :: (gradedSign
          (fun k => Odd k ∧ Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm))
          y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b)))))

theorem bulkQDEOrdinaryTangentExpansion
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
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
    (i t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ) (j : ℕ)
    (hP : ∀ l, decide (deg l % 2 = 1) = true → P l ≤ 1) :
    letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    (((fourierLeftBulkCoefficient (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
      genusZeroFundamentalSolution B b (fun k => decide (deg k % 2 = 1)) cor (b t)
        (decide (deg t % 2 = 1)) d (P + Finsupp.single i 1) (j + 1)) =
      ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P,
        (((bulkKoszulSign (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
            ((PP.1.toMultiset.sort (· ≤ ·) ++ PP.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) •
          ∑ o : Fin N, (b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
              (b i) (decide (deg i % 2 = 1)) (b t) dd.1 PP.1)) o •
            genusZeroFundamentalSolution B b (fun k => decide (deg k % 2 = 1)) cor (b o)
              (decide (deg o % 2 = 1)) dd.2 PP.2 j) := by
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  have hbridge := bulkQDEOrdinaryTRRBridge Y b deg (fun k => decide (deg k % 2 = 1))
    (fun t => rfl) hb B cor hIn ω i t d P j
  have hexp : fundamentalSolutionTangentCoefficient B b (fun k => decide (deg k % 2 = 1)) cor
        b (fun k => decide (deg k % 2 = 1))
        (fun dd mm => (b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
            (b i) (decide (deg i % 2 = 1)) (b t) dd mm)).mapDomain
          (fun o : Fin N => ((o, 0) : Fin N × ℕ))) d P (-(j : ℤ)) =
      ∑ dd ∈ Finset.antidiagonal d, ∑ PP ∈ Finset.antidiagonal P,
        (((bulkKoszulSign (fun k => if decide (deg k % 2 = 1) then (1 : ℤ) else 0)
            ((PP.1.toMultiset.sort (· ≤ ·) ++ PP.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) •
          ∑ o : Fin N, (b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
              (b i) (decide (deg i % 2 = 1)) (b t) dd.1 PP.1)) o •
            genusZeroFundamentalSolution B b (fun k => decide (deg k % 2 = 1)) cor (b o)
              (decide (deg o % 2 = 1)) dd.2 PP.2 j) := by
    rw [fundamentalSolutionTangentCoefficient_eq_sum B b (fun k => decide (deg k % 2 = 1)) cor
      b (fun k => decide (deg k % 2 = 1)) _ d P (-(j : ℤ)) hP]
    refine Finset.sum_congr rfl fun dd _ => Finset.sum_congr rfl fun PP _ => ?_
    dsimp only
    rw [fundamentalSolutionPolynomialCoefficient_mapDomain_zero, Int.cast_smul_eq_zsmul,
      Finsupp.sum_fintype _ _ (fun o => by simp)]
  exact hbridge.trans hexp

end HodgeAtoms
