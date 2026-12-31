module

public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_bridge
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import Mathlib.Data.Finsupp.SMul

/-!
# Graded symmetry of the bulk derivative of the ordinary fundamental solution

Step B4 of the ordinary divisor equation route: swapping the derivative direction `i` and the
input basis direction `t` multiplies the bulk derivative of `M` by `(-1)^{|i||t|}`.
-/

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

public noncomputable section

namespace HodgeAtoms

/-- Graded symmetry of the left bulk derivative of the ordinary genus-zero fundamental solution
in the derivative direction `i` and input basis direction `t`, deduced from the ordinary bulk
quantum differential equation and graded symmetry of cotangent-power-zero correlators. -/
theorem genusZeroFundamentalSolution_bulk_derivative_symm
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
    (i t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : Fin N →₀ ℕ) (j : ℕ) :
    (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ) •
      genusZeroFundamentalSolution B b odd cor (b t) (odd t) d (m + Finsupp.single i 1) (j + 1)) =
      ((-1 : ℂ) ^ (if odd i = true ∧ odd t = true then 1 else 0)) •
        (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) t m : ℤ) : ℂ) •
          genusZeroFundamentalSolution B b odd cor (b i) (odd i) d (m + Finsupp.single t 1) (j + 1)) := by
  classical
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  set s : ℂ := (-1 : ℂ) ^ (if odd i = true ∧ odd t = true then 1 else 0) with hs_def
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
  let pOrd : Fin N → Fin N → effectiveNumericalCurveClasses Y.structureMap →
      (Fin N →₀ ℕ) → ((Fin N × ℕ) →₀ ℂ) :=
    fun u v dd mm => (b.repr (prodOrd (b u) (odd u) (b v) dd mm)).mapDomain
      (fun o : Fin N => ((o, 0) : Fin N × ℕ))
  have hqde1 :
      (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b odd cor (b t) (odd t) d (m + Finsupp.single i 1) (j + 1)) =
        fundamentalSolutionTangentCoefficient B b odd cor b odd (pOrd i t) d m (-(j : ℤ)) :=
    bulkQDEOrdinaryTRRBridge Y b deg odd hodd hb B cor hIn ω i t d m j
  have hqde2 :
      (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) t m : ℤ) : ℂ) •
        genusZeroFundamentalSolution B b odd cor (b i) (odd i) d (m + Finsupp.single t 1) (j + 1)) =
        fundamentalSolutionTangentCoefficient B b odd cor b odd (pOrd t i) d m (-(j : ℤ)) :=
    bulkQDEOrdinaryTRRBridge Y b deg odd hodd hb B cor hIn ω t i d m j
  have hdbc_smul : ∀ (c : ℂ) (mm : Fin N →₀ ℕ)
      (ev : List (Fin N) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
      descendantBulkCoefficient odd mm (fun word => c • ev word) =
        c • descendantBulkCoefficient odd mm ev := by
    intro c mm ev
    exact (descendantBulkCoefficient_map
      ((c • LinearMap.id (R := ℂ)
          (M := Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))).restrictScalars ℚ)
      odd mm ev).symm
  have hsign_eq : ∀ (u : Fin N) (k : ℕ),
      (((-1 : ℤ) ^ (if odd u = true then k else 0) : ℤ) : ℂ) =
        if Odd (deg u) ∧ Odd k then (-1 : ℂ) else 1 := by
    intro u k
    have hodd_iff : Odd (deg u) ↔ odd u = true := by
      rw [hodd u, decide_eq_true_eq, Nat.odd_iff]
    by_cases hu : odd u = true
    · have hdu : Odd (deg u) := hodd_iff.mpr hu
      simp only [hu, ↓reduceIte, hdu, true_and]
      rcases Nat.even_or_odd k with hk | hk
      · have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
        simp only [hnot, ↓reduceIte]
        rw [hk.neg_one_pow]
        norm_num
      · simp only [hk, ↓reduceIte]
        rw [hk.neg_one_pow]
        norm_num
    · have hdu : ¬ Odd (deg u) := fun h => hu (hodd_iff.mp h)
      simp [hu, hdu]
  have hprod_simplify : ∀ (u v : Fin N) (dd : effectiveNumericalCurveClasses Y.structureMap)
      (mm : Fin N →₀ ℕ),
      prodOrd (b u) (odd u) (b v) dd mm =
        ((if Odd (deg u) ∧ Odd (TauCeti.oddDegree (fun w => if odd w then (1 : ZMod 2) else 0) mm)
            then (-1 : ℂ) else 1) *
          (if Odd (deg v) ∧ Odd (TauCeti.oddDegree (fun w => if odd w then (1 : ZMod 2) else 0) mm)
            then (-1 : ℂ) else 1)) •
          B.symm (descendantBulkCoefficient odd mm (fun word =>
            cor dd 0 (b u :: b v :: word.map (⇑b)))) := by
    intro u v dd mm
    set k := TauCeti.oddDegree (fun w => if odd w then (1 : ZMod 2) else 0) mm
    change (((-1 : ℤ) ^ (if odd u = true then k else 0)) •
      B.symm (descendantBulkCoefficient odd mm (fun word =>
        cor dd 0 (b u :: (gradedSign (fun n => Odd n ∧ Odd k) (b v) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b))))) = _
    have hgs : (gradedSign (fun n => Odd n ∧ Odd k) (b v) :
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) =
        (if Odd (deg v) ∧ Odd k then (-1 : ℂ) else 1) • b v :=
      gradedSign_basis Y b deg hb (fun n => Odd n ∧ Odd k) v
    have hcor : (fun word : List (Fin N) =>
        cor dd 0 (b u :: (gradedSign (fun n => Odd n ∧ Odd k) (b v) :
          OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b))) =
        (fun word : List (Fin N) =>
          (if Odd (deg v) ∧ Odd k then (-1 : ℂ) else 1) •
            cor dd 0 (b u :: b v :: word.map (⇑b))) := by
      funext word
      rw [hgs]
      exact ordinaryCor_smul_insert Y B cor hIn dd 0 [b u] (word.map (⇑b))
        (if Odd (deg v) ∧ Odd k then (-1 : ℂ) else 1) (b v)
    rw [hcor, hdbc_smul, map_smul, ← Int.cast_smul_eq_zsmul ℂ, hsign_eq u k, smul_smul]
  have hp : pOrd i t = s • pOrd t i := by
    funext dd mm
    change (b.repr (prodOrd (b i) (odd i) (b t) dd mm)).mapDomain (fun o => (o, 0)) =
      s • (b.repr (prodOrd (b t) (odd t) (b i) dd mm)).mapDomain (fun o => (o, 0))
    have hprod_eq : prodOrd (b i) (odd i) (b t) dd mm =
        s • prodOrd (b t) (odd t) (b i) dd mm := by
      rw [hprod_simplify i t dd mm, hprod_simplify t i dd mm]
      have hswap : (fun word : List (Fin N) => cor dd 0 (b i :: b t :: word.map (⇑b))) =
          (fun word : List (Fin N) => s • cor dd 0 (b t :: b i :: word.map (⇑b))) := by
        funext word
        simpa [hs_def] using ordinaryCor_adjacent_swap Y b deg odd hodd hb B cor hIn dd [] i t word
      rw [hswap, hdbc_smul, map_smul, smul_comm, mul_comm]
    rw [hprod_eq, map_smul, Finsupp.mapDomain_smul]
  rw [hqde1, hqde2, hp, fundamentalSolutionTangentCoefficient_smul]

end HodgeAtoms
