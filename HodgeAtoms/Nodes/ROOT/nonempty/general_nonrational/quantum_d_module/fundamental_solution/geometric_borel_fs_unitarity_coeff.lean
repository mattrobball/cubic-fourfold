module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_zero_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Equivariant fundamental-solution unitarity, coefficientwise, given geometric Borel inputs. -/
@[blueprint "geometric_borel_fs_unitarity_coeff"]
theorem geometricBorelFSUnitarityCoeff
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (Aw : InvertibleSheaf W.scheme) (hAw : IsAmple W.scheme Aw)
    (L : ℕ) :
    let HW := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let DW := effectiveNumericalCurveClasses W.structureMap
    let ωW : AmpleRealDivisorClass W.scheme :=
      ⟨1, one_pos, fun _ => Aw, fun _ => hAw, fun _ => 1, fun _ => one_pos⟩
    letI : Finset.HasAntidiagonal DW := effectiveCurveAntidiagonal W.structureMap ωW
    ∀ (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
      (degreeW : Fin (L + 1) → ℕ) (_unitW : bW 0 = 1)
      (_homogeneousW : ∀ j k, k ≠ degreeW j → (bW j) k = 0)
      (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
      (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
      (_hIn : GeometricBorelFundamentalSolutionInputs W BW corW)
      (a b : Fin (L + 1)) (d : DW) (m : ({a : ℕ // 0 < a}) →₀ ℕ)
      (_hm : ∀ i, equivariantBulkOdd degreeW i = true → m i ≤ 1) (N : ℕ),
      (∑ p ∈ Finset.antidiagonal d,
       ∑ q ∈ Finset.antidiagonal m,
       ∑ j₁ ∈ Finset.range (N + 1),
         let c₁ := genusZeroFundamentalSolution BW
           (equivariantBulkClass W (fun i => bW i)) (equivariantBulkOdd degreeW)
           corW (bW a) (decide (degreeW a % 2 = 1)) p.1 q.1 j₁
         let c₂ := genusZeroFundamentalSolution BW
           (equivariantBulkClass W (fun i => bW i)) (equivariantBulkOdd degreeW)
           corW (bW b) (decide (degreeW b % 2 = 1)) p.2 q.2 (N - j₁)
         let word := q.1.toMultiset.sort ++ q.2.toMultiset.sort
         let mulSign : ℤ :=
           bulkKoszulSign (fun i => if equivariantBulkOdd degreeW i then 1 else 0) word.get
         let oddCount₂ := q.2.toMultiset.toList.countP (equivariantBulkOdd degreeW)
         (-1 : Polynomial ℂ) ^ j₁ * (mulSign : Polynomial ℂ) *
           ∑ t : Fin (L + 1), (bW.repr c₁ t) *
             (-1 : Polynomial ℂ) ^ ((degreeW t % 2) * oddCount₂) *
             BW (bW t) c₂) =
        if N = 0 ∧ d = 0 ∧ m = 0 then BW (bW a) (bW b) else 0 := by
  intro HW DW ωW bW degreeW unitW homogeneousW BW corW hIn a b d m hm N
  letI : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  letI : Finset.HasAntidiagonal DW := effectiveCurveAntidiagonal W.structureMap ωW
  rcases N with _ | N
  · simpa using unitarityZeroCoeff BW bW (equivariantBulkClass W (fun i => bW i))
      (equivariantBulkOdd degreeW) degreeW corW
      (effectiveCurveAntidiagonal_zero W.structureMap ωW) a b
      (decide (degreeW a % 2 = 1)) (decide (degreeW b % 2 = 1)) d m
  · by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hdm
      rw [ite_eq_right (by simp)]
      rw [effectiveCurveAntidiagonal_zero W.structureMap ωW, Finsupp.antidiagonal_zero]
      simp only [Finset.sum_singleton]
      apply Finset.sum_eq_zero
      intro j₁ hj
      rcases Nat.eq_zero_or_pos j₁ with h0 | hpos
      · subst h0
        rw [Nat.sub_zero]
        rw [genusZeroFundamentalSolution_succ]
        simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [genusZeroFundamentalSolution_succ]
        simp
    · rw [ite_eq_right (by simp)]
      ext r
      rw [Polynomial.coeff_zero]
      let s := r + TopologicalSpace.dim W.scheme + m.support.sup Subtype.val + 2
      have hs : ∀ u ∈ m.support, u.val ≤ (s+1)*(L+1) := by
        intro u hu
        have := Finset.le_sup (f := Subtype.val) hu
        rw [Nat.mul_succ]
        omega
      obtain ⟨V, vd, A, hA, Bs, corS, ι, R, c, bs, hS, hι, hdown, hsur, hc,
        hP, hC, hconst, hnil, hbs⟩ :=
        geometricBorelStage_models W L bW degreeW homogeneousW BW corW hIn s (by omega) (by omega)
      refine fsUnit_stage_vanishing V A hA BW corW
        (correlator_slot_smul W corW hIn.2 borelLambda_aeval_punit_injective)
        bW degreeW (equivariantBulkClass W (fun i => bW i)) ?_ a b d m hm hs r
        (by omega) (N+1) (Nat.succ_ne_zero _) Bs corS hS R hsur hconst hnil
        c hc hP ι hι hdown hC bs hbs
      intro u
      change _ = Polynomial.aeval (borelLambda (ComplexPoint W.over) ℂ)
        (Polynomial.X ^ (equivariantBulkIndex L u).2 : Polynomial ℂ) *
          bW (equivariantBulkIndex L u).1
      rw [map_pow, Polynomial.aeval_X]
      exact rfl

end HodgeAtoms
