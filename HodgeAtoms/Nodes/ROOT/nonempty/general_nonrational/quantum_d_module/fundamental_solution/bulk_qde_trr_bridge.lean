module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.fundamental_solution_polynomial_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_plug
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_qde_trr_bridge_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_sym
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_ordinary
import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

public section

namespace HodgeAtoms

/-- Ordinary bulk-direction coefficient identity from genus-zero TRR: left superderivative of
`M(τ)φ_t` equals the fundamental-solution image of `φ_i ⋆_τ φ_t`. The basis is homogeneous:
`b t` has degree `deg t`, so the parity label `odd t` is the actual parity of `b t` (without
this link the identity fails: relabelling an even basis class odd makes the left
superderivative coefficient vanish at a repeated coordinate while the right side is a
generally nonzero primary correlator). -/
@[blueprint "bulk_qde_trr_bridge"]
theorem bulkQDEOrdinaryTRRBridge
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (odd : Fin N → Bool) (_hodd : ∀ t, odd t = decide (deg t % 2 = 1))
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
    (i t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (m : Fin N →₀ ℕ) (j : ℕ) :
    letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ω
    let prodOrd : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ → Bool →
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →
        effectiveNumericalCurveClasses Y.structureMap → (Fin N →₀ ℕ) →
        OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      fun x xOdd y dd mm =>
        (((-1 : ℤ) ^ (if xOdd then TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm
          else 0)) •
          B.symm (descendantBulkCoefficient odd mm (fun word =>
            cor dd 0 (x :: (gradedSign
                (fun k => Odd k ∧ Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm))
                y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :: word.map (⇑b)))))
    let pOrd : effectiveNumericalCurveClasses Y.structureMap → (Fin N →₀ ℕ) → ((Fin N × ℕ) →₀ ℂ) :=
      fun dd mm => (b.repr (prodOrd (b i) (odd i) (b t) dd mm)).mapDomain
        (fun o : Fin N => ((o, 0) : Fin N × ℕ))
    (((fourierLeftBulkCoefficient (fun k => if odd k then (1 : ℤ) else 0) i m : ℤ) : ℂ) •
      genusZeroFundamentalSolution B b odd cor (b t) (odd t) d (m + Finsupp.single i 1) (j + 1)) =
      fundamentalSolutionTangentCoefficient B b odd cor b odd pOrd d m (-(j : ℤ)) := by
  classical
  by_cases hj : j = 0
  · exact bulkQDEOrdinaryTRRBridge_zero Y b deg odd _hodd hb B cor hIn ω i t d m j hj
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  extract_lets prodOrd pOrd
  set parity : Fin N → ℤ := fun k => if odd k then (1 : ℤ) else 0
  set mon : Fin N →₀ ℕ := m + Finsupp.single i 1
  by_cases hsq : ∀ j : Fin N, odd j = true → m j ≤ 1
  · -- Odd-squarefree bulk monomial: unfold both sides, then match by TRR.
    rw [fundamentalSolutionTangentCoefficient_eq_sum (hodd := hsq)]
    have hmon : ¬ (d = 0 ∧ mon = 0) := by
      rintro ⟨-, hm⟩
      have hi := DFunLike.congr_fun hm i
      simp only [mon, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at hi
      omega
    rw [genusZeroFundamentalSolution_succ B b odd cor (b t) (odd t) d mon j, ite_eq_right hmon]
    -- Each product-loop summand is supported on loop level 0, so it is a sum of
    -- fundamental-solution values in the basis directions.
    simp only [pOrd, fundamentalSolutionPolynomialCoefficient_mapDomain_zero]
    -- Compare through the pairing: the left side is already a dual class.
    apply_fun (⇑B)
    · simp only [map_smul, map_sum, LinearEquiv.apply_symm_apply]
      -- Left side is the signed bulk coefficient at `m + e_i`. Right side is the
      -- antidiagonal assembly of `M` on the product loop.
      cases j with
      | zero => exact (hj rfl).elim
      | succ k =>
        -- Positive loop level: apply genusZeroTRR at the test marking, then reassemble.
        simp only [prodOrd]
        have hprod : ∀ (dd : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ),
            ((-1 : ℤ) ^ (if odd i = true then
                TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) mm
              else 0)) •
              B.symm (descendantBulkCoefficient odd mm (fun word => cor dd 0 (b i ::
                (gradedSign (fun k => Odd k ∧
                  Odd ((TauCeti.oddDegree
                    (fun t => if odd t = true then (1 : ZMod 2) else 0)) mm))
                  (b t)) :: word.map (⇑b)))) =
            ((-1 : ℂ) ^ (if odd i = true then mm.toMultiset.toList.countP odd else 0)) •
              B.symm (descendantBulkCoefficient odd mm (fun word => cor dd 0 (b i ::
                (((-1 : ℂ) ^ (if Odd (deg t) ∧ Odd (mm.toMultiset.toList.countP odd)
                  then 1 else 0)) • b t) :: word.map (⇑b)))) := by
          intro dd mm
          rw [oddDegree_eq_countP, gradedSign_basis Y b deg hb]
          have hscalar : (((-1 : ℤ) ^ (if odd i = true then
                mm.toMultiset.toList.countP odd else 0) : ℂ)) =
              (-1 : ℂ) ^ (if odd i = true then mm.toMultiset.toList.countP odd else 0) := by
            simp
          rw [← hscalar, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
          congr 1
          congr 1
          congr 1
          funext word
          by_cases hP : Odd (deg t) ∧ Odd (mm.toMultiset.toList.countP odd) <;>
            simp [hP]
        simp only [hprod]
        exact bulkQDETRRStep B b (fun e => B.symm (Module.Basis.coord b e)) deg odd cor
          (fun D => ordinaryCor_hsymList_of_adjacent Y b deg odd _hodd hb B cor hIn D
            (fun n a b h => complexDescendantCorrelator_adjacent_swap Y n a b h D))
          (ordinaryCor_hsymFull0 Y b deg odd _hodd hb B cor hIn)
          (ordinaryCor_smul_insert Y B cor hIn) (ordinaryCor_add_insert Y B cor hIn)
          (ordinaryCor_hglue Y b deg odd _hodd hb B cor hIn)
          (ordinaryCor_hvanish Y b deg odd _hodd hb B cor hIn)
          (ordinaryCor_hTRR_of_adjacent Y b deg odd _hodd hb B cor hIn
            (fun D n a b h => complexDescendantCorrelator_adjacent_swap Y n a b h D))
          (fun j => by simp [Nat.odd_iff, _hodd j])
          (ordinaryCor_twoPointVanishing Y b deg odd _hodd hb B cor hIn)
          i t d m k hsq
    · exact LinearEquiv.injective B
  · -- A repeated odd coordinate kills the tangent coefficient and the left derivative.
    rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree (hodd := hsq)]
    push Not at hsq
    obtain ⟨r, hrOdd, hr⟩ := hsq
    have hr1 : 1 < m r := by omega
    have hrep : ∃ q, Odd (parity q) ∧ 1 < m q + Finsupp.single i 1 q := by
      refine ⟨r, ?_, ?_⟩
      · change Odd (if odd r = true then (1 : ℤ) else 0)
        rw [hrOdd]
        decide
      · have hle : m r ≤ m r + Finsupp.single i 1 r := Nat.le_add_right _ _
        omega
    rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd parity i m hrep]
    simp

end HodgeAtoms
