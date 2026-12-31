module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_bulk_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_bulk_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_divisor_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_divisor_step
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import Mathlib.Tactic.Ring

/-!
# The Fin-indexed unitarity identity by loop-level induction

`ordinaryFSUnitarity_fsUnit_eq`: for a Fin-based homogeneous basis of the complex ordinary
cohomology ring of `Y(ℂ)`, the unitarity sum at loop power `k` equals the pairing of the two
input classes when `k = 0`, `d = 0` and `m = 0`, and equals zero otherwise. The induction
step uses the bulk step `fsUnit_bulk_step` on nonzero bulk monomials, the divisor step
`fsUnit_divisor_step` on the stable divisor equation `ordinaryFSUnitarity_hdiv` when the
bulk monomial is zero and the class is nonzero, and the class-zero three-point equation
`genusZeroFundamentalSolution_succ` on the remaining identity terms.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

/-- The unitarity sum of the ordinary genus-zero fundamental solution at loop power `k`:
it is `BY (b a) (b c)` at the identity term and vanishes away from it. -/
theorem ordinaryFSUnitarity_fsUnit_eq
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    {C : ℕ}
    (b : Module.Basis (Fin C) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin C → ℕ)
    (odd : Fin C → Bool) (hodd : ∀ t, odd t = decide (deg t % 2 = 1))
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (BY : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (corY : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y BY corY)
    (Ay : InvertibleSheaf Y.scheme) (hAy : IsAmple Y.scheme Ay)
    (k : ℕ) (a c : Fin C)
    (d : effectiveNumericalCurveClasses Y.structureMap) (m : Fin C →₀ ℕ)
    (hm : ∀ j, odd j = true → m j ≤ 1) :
    let ωY : AmpleRealDivisorClass Y.scheme :=
      ⟨1, one_pos, fun _ => Ay, fun _ => hAy, fun _ => 1, fun _ => one_pos⟩
    letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
      effectiveCurveAntidiagonal Y.structureMap ωY
    (∑ p ∈ Finset.antidiagonal d, ∑ q ∈ Finset.antidiagonal m,
      ∑ j₁ ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j₁ *
          (bulkKoszulSign (fun i => ite (odd i = true) (1 : ℤ) 0)
            (List.get (Multiset.sort (Finsupp.toMultiset (Prod.fst q)) (· ≤ ·) ++
              Multiset.sort (Finsupp.toMultiset (Prod.snd q)) (· ≤ ·))) : ℂ) *
          ∑ t, Module.Basis.repr b
            (genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a)
              (Prod.fst p) (Prod.fst q) j₁) t *
            (-1 : ℂ) ^ ((ite (odd t = true) (1 : ℕ) 0) *
              Multiset.countP (fun i => odd i = true)
                (Finsupp.toMultiset (Prod.snd q))) *
            BY.toLinearMap (b t)
              (genusZeroFundamentalSolution BY (fun i => b i) odd corY (b c) (odd c)
                (Prod.snd p) (Prod.snd q) (k - j₁)))
      = if k = 0 ∧ d = 0 ∧ m = 0 then BY.toLinearMap (b a) (b c) else 0 := by
  classical
  dsimp only
  let ωY : AmpleRealDivisorClass Y.scheme :=
    ⟨1, one_pos, fun _ => Ay, fun _ => hAy, fun _ => 1, fun _ => one_pos⟩
  letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap) :=
    effectiveCurveAntidiagonal Y.structureMap ωY
  have hM0 := ordinaryFSUnitarity_hM0 Y b odd BY corY
  have hMpar := ordinaryFSUnitarity_hMpar Y b deg odd hodd hb BY corY hIn
  have hQDE := ordinaryFSUnitarity_hQDE Y b deg odd hodd hb BY corY hIn
  have hFrob := ordinaryFSUnitarity_hFrob Y b deg odd hodd hb BY corY hIn
  induction k generalizing a c d m hm with
  | zero =>
    by_cases hdm : d = 0 ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hdm
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩,
        effectiveCurveAntidiagonal_zero Y.structureMap ωY,
        Finset.sum_singleton, Finsupp.antidiagonal_zero, Finset.sum_singleton,
        Finset.range_one, Finset.sum_singleton]
      dsimp only
      rw [hM0 a 0 0, hM0 c 0 0]
      simp only [Finsupp.toMultiset_zero,
        and_self_iff, ite_true,
        Multiset.countP_zero, Nat.mul_zero, pow_zero, mul_one, one_mul]
      have hkap : (bulkKoszulSign (fun i => ite (odd i = true) (1 : ℤ) 0)
          ((Multiset.sort 0 fun x1 x2 => x1 ≤ x2) ++
            Multiset.sort 0 fun x1 x2 => x1 ≤ x2).get : ℂ) = 1 := by
        have e : (Multiset.sort (0 : Multiset (Fin C)) (fun x1 x2 : Fin C => x1 ≤ x2)) =
            ([] : List (Fin C)) := by
          simp
        rw [e, List.nil_append]
        have h := bulkQDETRRKoszulSorted (fun i => ite (odd i = true) (1 : ℤ) 0) []
          List.Pairwise.nil
        rw [h]
        exact Int.cast_one
      rw [hkap, one_mul]
      exact pairing_sum_repr_left b BY.toLinearMap (b a) (b c)
    · rw [ite_eq_right (fun hcon => hdm ⟨hcon.2.1, hcon.2.2⟩)]
      apply Finset.sum_eq_zero
      intro p hp
      apply Finset.sum_eq_zero
      intro q hq
      have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hq' : q.1 + q.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      apply Finset.sum_eq_zero
      intro j₁ hj
      have hj0 : j₁ = 0 := by
        have hjlt := Finset.mem_range.mp hj
        omega
      subst hj0
      by_cases hpq : p.1 = 0 ∧ q.1 = 0
      · have hp2 : p.2 = d := by rw [← hp', hpq.1, zero_add]
        have hq2 : q.2 = m := by rw [← hq', hpq.2, zero_add]
        have hne' : ¬(p.2 = 0 ∧ q.2 = 0) := by
          rintro ⟨h1, h2⟩
          exact hdm ⟨hp2 ▸ h1, hq2 ▸ h2⟩
        have hc₂ : genusZeroFundamentalSolution BY (fun i => b i) odd corY (b c) (odd c)
            p.2 q.2 0 = 0 := by
          rw [genusZeroFundamentalSolution_zero]
          exact ite_eq_right hne'
        rw [Nat.sub_zero]
        simp only [hc₂, map_zero, mul_zero, Finset.sum_const_zero]
      · have hc₁ : genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a)
            p.1 q.1 0 = 0 := by
          rw [genusZeroFundamentalSolution_zero]
          exact ite_eq_right hpq
        simp [hc₁]
  | succ k ih =>
    by_cases hne : m ≠ 0
    · rw [ite_eq_right (fun hcon => Nat.succ_ne_zero k hcon.1)]
      exact fsUnit_bulk_step (b := b) (odd := odd) (B := BY.toLinearMap)
        (M := fun idx d' m' j =>
          genusZeroFundamentalSolution BY (fun i => b i) odd corY (b idx) (odd idx) d' m' j)
        (P := fun i a d m =>
          ((-1 : ℤ) ^ (if odd i then TauCeti.oddDegree (fun t =>
            if odd t then (1 : ZMod 2) else 0) m else 0)) •
            BY.symm (descendantBulkCoefficient odd m (fun word =>
              corY d 0
                (b i :: (gradedSign (fun k => Odd k ∧ Odd (TauCeti.oddDegree
                  (fun t => if odd t then (1 : ZMod 2) else 0) m)) (b a) ::
                  word.map (⇑b))))))
        (hM0 := hM0) (hMpar := hMpar) (hQDE := ordinaryFSUnitarity_hQDE Y b deg odd hodd hb BY corY hIn ωY) (hFrob := hFrob)
        (N := k) (hN := ih) a c d m hm hne
    · rw [not_ne_iff] at hne
      subst hne
      by_cases hd : d ≠ 0
      · rw [ite_eq_right (fun hcon => hd hcon.2.1)]
        refine fsUnit_divisor_step (b := b) (odd := odd) (B := BY.toLinearMap)
          (M := fun idx d' m' j =>
            genusZeroFundamentalSolution BY (fun i => b i) odd corY (b idx) (odd idx) d' m' j)
          (x := fun i => (b.repr (ordinaryFSUnitarity_c1Class Y Ay)) i)
          (E := ordinaryFSUnitarity_c1Degree Y Ay)
          (X := LinearMap.mulLeft ℂ (ordinaryFSUnitarity_c1Class Y Ay))
          (hX := fun u v => ordinaryFSUnitarity_hX Y BY corY hIn Ay u v)
          (hM0 := hM0)
          (hdiv := fun a' d' j =>
            ordinaryFSUnitarity_hdiv Y b deg odd hodd hb BY corY hIn Ay hAy a' d' j)
          (hx := fun i hxi => ordinaryFSUnitarity_repr_even Y b deg hb odd hodd Ay i hxi)
          (N := k) a c d (ordinaryFSUnitarity_c1Degree_ne_zero Y Ay hAy d hd) ?_
        intro i hxi
        have hsingle_ne : Finsupp.single i 1 ≠ 0 := by
          intro hzero
          have hcongr := congrArg (fun f : Fin C →₀ ℕ => f i) hzero
          simp at hcongr
        exact fsUnit_bulk_step (b := b) (odd := odd) (B := BY.toLinearMap)
          (M := fun idx d' m' j =>
            genusZeroFundamentalSolution BY (fun i => b i) odd corY (b idx) (odd idx) d' m' j)
          (P := fun i a d m =>
                    ((-1 : ℤ) ^ (if odd i then TauCeti.oddDegree (fun t =>
                      if odd t then (1 : ZMod 2) else 0) m else 0)) •
                      BY.symm (descendantBulkCoefficient odd m (fun word =>
                        corY d 0
                          (b i :: (gradedSign (fun k => Odd k ∧ Odd (TauCeti.oddDegree
                            (fun t => if odd t then (1 : ZMod 2) else 0) m)) (b a) ::
                            word.map (⇑b))))))
          (hM0 := hM0) (hMpar := hMpar) (hQDE := ordinaryFSUnitarity_hQDE Y b deg odd hodd hb BY corY hIn ωY) (hFrob := hFrob)
          (N := k) (hN := ih) a c d (Finsupp.single i 1)
          (hm := by
            intro k' _
            by_cases hkk : k' = i
            · rw [hkk, Finsupp.single_eq_same]
            · rw [Finsupp.single_eq_of_ne hkk]; omega)
          hsingle_ne
      · rw [not_not] at hd
        rw [hd, ite_eq_right (fun hcon => Nat.succ_ne_zero k hcon.1)]
        have hanti0 : Finset.antidiagonal
            (0 : effectiveNumericalCurveClasses Y.structureMap) = {(0, 0)} :=
          effectiveCurveAntidiagonal_zero Y.structureMap ωY
        rw [hanti0, Finset.sum_singleton]
        have hq0 : ∀ q ∈ Finset.antidiagonal (0 : Fin C →₀ ℕ), q.1 + q.2 = 0 :=
          fun q hq => Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        apply Finset.sum_eq_zero
        intro q hq
        have hqsum := hq0 q hq
        by_cases hq1 : q.1 = 0
        · have hq2 : q.2 = 0 := by
            rw [hq1, zero_add] at hqsum
            exact hqsum
          rw [hq1, hq2]
          dsimp only
          apply Finset.sum_eq_zero
          intro j₁ hj
          have hjmem : j₁ < k + 2 := Finset.mem_range.mp hj
          by_cases hjle : j₁ ≤ k
          · have hc₂ : genusZeroFundamentalSolution BY (fun i => b i) odd corY (b c) (odd c)
                0 0 (k + 1 - j₁) = 0 := by
              have hpos : 0 < k + 1 - j₁ := by omega
              have hne' := Nat.ne_of_gt hpos
              rcases Nat.exists_eq_succ_of_ne_zero hne' with ⟨k', hk'⟩
              rw [hk', genusZeroFundamentalSolution_succ,
                ite_eq_left
                  (show (0 : effectiveNumericalCurveClasses Y.structureMap) = 0 ∧
                    (0 : Fin C →₀ ℕ) = 0 from ⟨rfl, rfl⟩)]
            rw [hc₂]
            simp only [map_zero, mul_zero, Finset.sum_const_zero]
          · have hjN : j₁ = k + 1 := by omega
            subst hjN
            have hc₁ : genusZeroFundamentalSolution BY (fun i => b i) odd corY (b a) (odd a)
                0 0 (k + 1) = 0 := by
              rw [genusZeroFundamentalSolution_succ,
                ite_eq_left
                  (show (0 : effectiveNumericalCurveClasses Y.structureMap) = 0 ∧
                    (0 : Fin C →₀ ℕ) = 0 from ⟨rfl, rfl⟩)]
            rw [hc₁]
            simp only [map_zero, Finsupp.zero_apply, zero_mul, mul_zero,
              Finset.sum_const_zero]
        · have hq1z : q.1 = 0 ∧ q.2 = 0 := by simpa using hqsum
          exfalso
          exact hq1 hq1z.1

end HodgeAtoms
