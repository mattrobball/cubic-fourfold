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
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical

public section

namespace HodgeAtoms

/-- The `j = 0` case of the ordinary bulk-direction coefficient identity: the left
superderivative coefficient of `M(τ)φ_t` at inverse-loop power `1` equals the
fundamental-solution tangent coefficient at inverse-loop power `0` of the
product-loop coefficient. -/
theorem bulkQDEOrdinaryTRRBridge_zero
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
    (i t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (m : Fin N →₀ ℕ)
    (j : ℕ) (hj : j = 0) :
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
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ω
  extract_lets prodOrd pOrd
  set parity : Fin N → ℤ := fun k => if odd k then (1 : ℤ) else 0
  set mon : Fin N →₀ ℕ := m + Finsupp.single i 1
  by_cases hsq : ∀ j : Fin N, odd j = true → m j ≤ 1
  · rw [fundamentalSolutionTangentCoefficient_eq_sum (hodd := hsq)]
    have hmon : ¬ (d = 0 ∧ mon = 0) := by
      rintro ⟨-, hm⟩
      have hi := DFunLike.congr_fun hm i
      simp only [mon, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at hi
      omega
    rw [genusZeroFundamentalSolution_succ B b odd cor (b t) (odd t) d mon j, ite_eq_right hmon]
    simp only [pOrd, fundamentalSolutionPolynomialCoefficient_mapDomain_zero]
    subst hj
    apply_fun (⇑B)
    · simp only [map_smul, map_sum, LinearEquiv.apply_symm_apply]
      simp only [genusZeroFundamentalSolution_zero]
      have hdeg0 : ∀ degrees ∈ Finset.antidiagonal d, degrees ≠ (d, (0 : _)) →
          (∑ powers ∈ Finset.antidiagonal m,
            B (bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
                (((powers.1.toMultiset.sort (fun a b => a ≤ b)) ++
                  (powers.2.toMultiset.sort (fun a b => a ≤ b))).get) •
              (b.repr (prodOrd (b i) (odd i) (b t) degrees.1 powers.1)).sum (fun o c =>
                c • if degrees.2 = 0 ∧ powers.2 = 0 then b o else 0))) = 0 := by
        intro degrees hmem hne
        have h2 : degrees.2 ≠ 0 := by
          rintro h0
          apply hne
          have hadd := Finset.mem_antidiagonal.mp hmem
          rw [h0, add_zero] at hadd
          exact Prod.ext hadd h0
        apply Finset.sum_eq_zero
        intro powers _
        have hif : ¬ (degrees.2 = 0 ∧ powers.2 = 0) := by
          rintro ⟨h0, -⟩
          exact h2 h0
        simp only [ite_eq_right hif, smul_zero]
        rw [Finsupp.sum_fintype _ _ (by intro _; rfl)]
        simp only [Finset.sum_const_zero, zsmul_zero, map_zero]
      rw [Finset.sum_eq_single_of_mem (a := (d, (0 : _))) (by simp) hdeg0]
      dsimp only
      have hmon0 : ∀ powers ∈ Finset.antidiagonal m, powers ≠ (m, (0 : Fin N →₀ ℕ)) →
          B (bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
              (((powers.1.toMultiset.sort (fun a b => a ≤ b)) ++
                (powers.2.toMultiset.sort (fun a b => a ≤ b))).get) •
            (b.repr (prodOrd (b i) (odd i) (b t) d powers.1)).sum (fun o c =>
              c • if (0 : effectiveNumericalCurveClasses Y.structureMap) = 0 ∧
                powers.2 = 0 then b o else 0)) = 0 := by
        intro powers hmem hne
        have h2 : powers.2 ≠ 0 := by
          rintro h0
          apply hne
          have hadd := Finset.mem_antidiagonal.mp hmem
          rw [h0, add_zero] at hadd
          exact Prod.ext hadd h0
        simp only [h2, and_false, ite_false, smul_zero]
        rw [Finsupp.sum_fintype _ _ (by intro _; rfl)]
        simp only [Finset.sum_const_zero, zsmul_zero, map_zero]
      rw [Finset.sum_eq_single_of_mem (a := (m, (0 : Fin N →₀ ℕ))) (by simp) hmon0]
      dsimp only
      have hsign : bulkKoszulSign (fun j => if odd j = true then (1 : ℤ) else 0)
          ((m.toMultiset.sort (fun a b => a ≤ b) ++
            ((0 : Fin N →₀ ℕ).toMultiset.sort (fun a b => a ≤ b))).get) = 1 := by
        classical
        let w : Fin N → ℤ := fun j => if odd j = true then (1 : ℤ) else 0
        let lst := m.toMultiset.sort (fun a b => a ≤ b) ++
          ((0 : Fin N →₀ ℕ).toMultiset.sort (fun a b => a ≤ b))
        have hmono : ∀ a b : Fin lst.length, a < b → lst.get a ≤ lst.get b := by
          have hpw : lst.Pairwise (fun a b => a ≤ b) := by
            unfold lst
            rw [Finsupp.toMultiset_zero, Multiset.sort_zero, List.append_nil]
            exact Multiset.pairwise_sort m.toMultiset (fun a b => a ≤ b)
          intro a b hab
          exact List.pairwise_iff_get.mp hpw a b hab
        suffices ∀ (n : ℕ) (ℓ : Fin n → Fin N), (∀ a b : Fin n, a < b → ℓ a ≤ ℓ b) →
            bulkKoszulSign w ℓ = 1 from this _ lst.get hmono
        intro n
        induction n with
        | zero =>
          intro ℓ _
          exact bulkKoszulSign_empty w ℓ
        | succ n ih =>
          intro ℓ hℓ
          have hcount : (List.ofFn fun i : Fin n => ℓ i.succ).countP
              (fun y => decide (Odd (w (ℓ 0)) ∧ Odd (w y) ∧ y < ℓ 0)) = 0 := by
            refine List.countP_eq_zero.mpr ?_
            intro y hy
            obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
            have hdec : decide (Odd (w (ℓ 0)) ∧ Odd (w (ℓ k.succ)) ∧ ℓ k.succ < ℓ 0) = false := by
              rw [decide_eq_false_iff_not]
              rintro ⟨-, -, hlt⟩
              exact not_lt_of_ge (hℓ 0 k.succ (Fin.succ_pos k)) hlt
            simp [hdec]
          rw [bulkKoszulSign_succ, hcount, pow_zero, one_mul]
          exact ih (fun i => ℓ i.succ) (fun a b hab =>
            hℓ a.succ b.succ (Fin.succ_lt_succ_iff.mpr hab))
      have hrepr : (b.repr (prodOrd (b i) (odd i) (b t) d m)).sum (fun o c => c • b o) =
          prodOrd (b i) (odd i) (b t) d m := by
        rw [Finsupp.sum_fintype _ _ (by intro o; exact zero_smul ℂ (b o))]
        exact b.sum_repr (prodOrd (b i) (odd i) (b t) d m)
      rw [hsign, one_zsmul]
      simp only [true_and, ite_true]
      rw [hrepr]
      simp only [prodOrd, map_zsmul, LinearEquiv.apply_symm_apply]
      by_cases htwice : odd i = true ∧ 1 ≤ m i
      · have hrep : ∃ q, Odd (parity q) ∧ 1 < m q + Finsupp.single i 1 q := by
          refine ⟨i, ?_, ?_⟩
          · change Odd (if odd i = true then (1 : ℤ) else 0)
            rw [htwice.1]
            decide
          · rw [Finsupp.single_eq_same]
            omega
        rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd parity i m hrep]
        simp
        have hbulk : descendantBulkCoefficient odd m (fun word =>
            cor d 0 (b i ::
              (gradedSign (fun k => Odd k ∧
                Odd ((TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0)) m))
                (b t)) ::
              word.map (⇑b))) = 0 := by
          refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero odd m _ ?_
          intro word hword
          have hmem : i ∈ word := by
            have hperm := List.mem_permutations.mp (List.mem_toFinset.mp hword)
            have hi' : i ∈ m.toMultiset.toList := by
              rw [← Multiset.mem_coe, Multiset.coe_toList, Finsupp.mem_toMultiset,
                Finsupp.mem_support_iff]
              exact Nat.one_le_iff_ne_zero.mp htwice.2
            exact hperm.symm.subset hi'
          exact ordinaryCor_eq_zero_of_odd_repeat Y b deg odd _hodd hb B cor hIn d i t _
            word hmem htwice.1
        simp [hbulk]
      · exact ordinaryCor_insert_identity Y b deg odd _hodd hb B cor hIn d i t m hsq htwice
    · exact LinearEquiv.injective B
  · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree (hodd := hsq)]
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
