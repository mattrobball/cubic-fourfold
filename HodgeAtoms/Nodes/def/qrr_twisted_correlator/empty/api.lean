module

public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import all HodgeAtoms.Nodes.«def».qrr_twisted_correlator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisted_evaluation_cycle_zero
import HodgeAtoms.Nodes.«def».qrr_flow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum BigOperators

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

/-- For the empty weight set, the fixed-class QRR twisted correlator is a constant polynomial in
`λ⁻¹`. -/
theorem qrrTwistedCorrelator_empty_fst_eq_C
    (F : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
      (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β a =
    Polynomial.C (((qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
      (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β a).coeff 0) := by
  classical
  have hFnProps := schemePower_projective_integral F n
  let : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  let : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  let : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  let : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  let : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (CommRingCat.of ℂ)) :=
    hFnProps.2.2.2.1
  have hval : (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β a =
      ∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
        Polynomial.monomial j
          (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))
            (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n) a)
            (projectiveCycleClassTotal (schemePower F.over n)
              (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
              (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
                (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b j))) := by
    change (∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
      (Polynomial.monomial j).comp
        ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
          (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
          (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
            (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b j))).comp
          (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n))))))
      (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n) a) = _
    rw [LinearMap.sum_apply]
    rfl
  have hsingle : (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β a =
      Polynomial.C
        (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))
          (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n) a)
          (projectiveCycleClassTotal (schemePower F.over n)
            (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((0 : ℕ) : ℤ))
            (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
              (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b 0))) := by
    rw [hval, Finset.sum_eq_single 0]
    · simp [Polynomial.monomial_zero_left]
    · intro j _ hj
      rw [qrrTwistedEvaluationCycle_empty_pos F n β b j hj, map_zero, map_zero, map_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
  rw [hsingle, Polynomial.coeff_C_zero]

/-- For the empty weight set, the numerical-class QRR twisted correlator is the constant polynomial
whose constant term is the complex descendant correlator. -/
theorem qrrTwistedCorrelator_empty_eq_C_complexDescendantCorrelator
    (F : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses F.structureMap)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
      (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).2 d a =
    Polynomial.C (complexDescendantCorrelator F n b d a) := by
  classical
  have hconst : (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).2 d a =
      Polynomial.C (((qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).2 d a).coeff 0) := by
    rw [qrrTwistedCorrelator_snd_apply_eq_sum]
    rw [Polynomial.finsetSum_coeff, map_sum]
    exact Finset.sum_congr rfl fun β _ => qrrTwistedCorrelator_empty_fst_eq_C F n b β a
  rw [hconst]
  congr 1
  let G : _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) ℂ :=
    (Polynomial.lcoeff ℂ 0).compMultilinearMap
      ((qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).2 d)
  suffices hG : G = complexDescendantCorrelator F n b d by
    exact congrArg (fun M => M a) hG
  refine (existsUnique_complexDescendantCorrelator F n b d).unique ?_
    (fun x => complexDescendantCorrelator_rational F n b d x)
  intro x
  change (((qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
    (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).2 d
    (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint F.over))) ∘ x)).coeff 0) =
    ((descendantCorrelators F n b).2 d x : ℂ)
  rw [qrrTwistedCorrelator_snd_apply_eq_sum, Polynomial.finsetSum_coeff,
    descendantNumericalCorrelator_eq_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hFnProps := schemePower_projective_integral F n
  let : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := hFnProps.1
  let : IsLocallyNoetherian (schemePower F.over n).left := hFnProps.2.1
  let : IsProjective (schemePower F.over n).hom := hFnProps.2.2.1
  let : (schemePower F.over n).left.Over (Spec (.of ℂ)) := ⟨(schemePower F.over n).hom⟩
  let : LocallyOfFiniteType ((schemePower F.over n).left ↘ Spec (CommRingCat.of ℂ)) :=
    hFnProps.2.2.2.1
  have hval : ((qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint F.over))) ∘ x)).coeff 0 =
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n)
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint F.over))) ∘ x))
        (projectiveCycleClassTotal (schemePower F.over n)
          (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((0 : ℕ) : ℤ))
          (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
            (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b 0)) := by
    have h0 : (qrrTwistedCorrelator F (∅ : Finset ℤ) (Finset.notMem_empty 0)
          (fun α => absurd α.2 (Finset.notMem_empty α.1)) n b).1 β
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint F.over))) ∘ x) =
        ∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
          Polynomial.monomial j
            (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n)))
              (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n)
                (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint F.over))) ∘ x))
              (projectiveCycleClassTotal (schemePower F.over n)
                (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
                (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
                  (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b j))) := by
      change (∑ j ∈ Finset.range ((Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat + 1),
        (Polynomial.monomial j).comp
          ((LinearMap.applyₗ' ℂ (projectiveCycleClassTotal (schemePower F.over n)
            (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - (j : ℤ))
            (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
              (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b j))).comp
            (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over n))))))
        (externalCupProduct ℂ n (Stack.schemePowerProjTop F.over n)
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint F.over))) ∘ x)) = _
      rw [LinearMap.sum_apply]
      rfl
    rw [h0, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Polynomial.coeff_monomial, hj]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hmem
  rw [hval]
  have hdim : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) = descendantCycleDim F n b β := by
    rw [descendantCycleDim_eq]
    let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
    let : SmoothOfRelativeDimension hd.choose F.structureMap := hd.choose_spec
    rw [Stack.gwVirtualDimension_eq F hd.choose n β]
  have hdim0 : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((0 : ℕ) : ℤ) =
      descendantCycleDim F n b β := by
    rw [← hdim]
    simp
  by_cases hneg : descendantCycleDim F n b β < 0
  · rw [descendantCorrelators_one_apply_neg F n b β x hneg, Rat.cast_zero]
    obtain ⟨r, hr⟩ := Int.eq_negSucc_of_lt_zero (hdim0.symm ▸ hneg)
    have htrans : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂)
        (z : TensorProduct ℤ ℚ (Chow.ChowGroup (schemePower F.over n).left m₁)),
        projectiveCycleClassTotal (schemePower F.over n) m₁ z =
          projectiveCycleClassTotal (schemePower F.over n) m₂ (h ▸ z) := by
      intro m₁ m₂ h z; subst h; rfl
    rw [htrans _ _ hr, (projectiveCycleClassTotal_apply (schemePower F.over n)).2 r, map_zero]
  · have hnn : 0 ≤ descendantCycleDim F n b β := le_of_not_gt hneg
    obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le hnn
    have hk0 : Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((0 : ℕ) : ℤ) = Int.ofNat k :=
      hdim0.trans hk'
    have hheq : HEq
        (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
          (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b 0)
        (descendantEvaluationCycle F n β b) :=
      qrrTwistedEvaluationCycle_zero F ∅ (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b
    have hcycleEq : projectiveCycleClassTotal (schemePower F.over n)
          (Stack.gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((0 : ℕ) : ℤ))
          (qrrTwistedEvaluationCycle F (∅ : Finset ℤ) (Finset.notMem_empty 0)
            (fun α => absurd α.2 (Finset.notMem_empty α.1)) n β b 0) =
        DirectSum.lof ℚ ℕ (fun i =>
            ↥(AlgebraicTopology.Singular.Homology ℚ
              (TopCat.of (ComplexPoint (schemePower F.over n))) i))
          (2 * k) (descendantCycleClass F n b β k hk') := by
      have hheq_proj : ∀ (m₁ m₂ : ℤ) (hm₁ : m₁ = Int.ofNat k) (hm₂ : m₂ = Int.ofNat k)
          (z₁ : TensorProduct ℤ ℚ (Chow.ChowGroup (schemePower F.over n).left m₁))
          (z₂ : TensorProduct ℤ ℚ (Chow.ChowGroup (schemePower F.over n).left m₂))
          (c : AlgebraicTopology.Singular.Homology ℚ
            (TopCat.of (ComplexPoint (schemePower F.over n))) (2 * k)),
          HEq z₁ z₂ →
          HEq (projectiveCycleClass (schemePower F.over n) m₂ z₂) c →
          projectiveCycleClassTotal (schemePower F.over n) m₁ z₁ =
            DirectSum.lof ℚ ℕ (fun i =>
                ↥(AlgebraicTopology.Singular.Homology ℚ
                  (TopCat.of (ComplexPoint (schemePower F.over n))) i))
              (2 * k) c := by
        intro m₁ m₂ hm₁ hm₂ z₁ z₂ c hz hc
        subst hm₁; subst hm₂
        cases eq_of_heq hz
        cases eq_of_heq hc
        exact (projectiveCycleClassTotal_apply (schemePower F.over n)).1 k z₁
      have hdesc : HEq
          (projectiveCycleClass (schemePower F.over n) (descendantCycleDim F n b β)
            (descendantEvaluationCycle F n β b))
          (descendantCycleClass F n b β k hk') := by
        unfold descendantCycleClass
        dsimp only
        exact (cast_heq _ _).symm
      exact hheq_proj _ _ hk0 hk' _ _ _ hheq hdesc
    rw [hcycleEq, totalMixedKroneckerPairing_lof_snd, externalCupProduct_rationalToComplex,
      descendantCorrelators_one_apply_ofNat F n b β x k hk']
    have hcomp : DirectSum.component ℂ ℕ
        (fun r => ↥((TopCat.of (ComplexPoint (schemePower F.over n))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (2 * k)
        (DirectSum.map (rationalToComplexCohomology
            (TopCat.of (ComplexPoint (schemePower F.over n))))
          (externalCupProduct ℚ n (Stack.schemePowerProjTop F.over n) x)) =
        rationalToComplexCohomology (TopCat.of (ComplexPoint (schemePower F.over n))) (2 * k)
          (DirectSum.component ℚ ℕ
            (fun r => ↥((TopCat.of (ComplexPoint (schemePower F.over n))).singularCohomology
              (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * k)
            (externalCupProduct ℚ n (Stack.schemePowerProjTop F.over n) x)) := by
      rfl
    rw [hcomp, liebermanRationalStructurePairingCompatibility]

end HodgeAtoms
