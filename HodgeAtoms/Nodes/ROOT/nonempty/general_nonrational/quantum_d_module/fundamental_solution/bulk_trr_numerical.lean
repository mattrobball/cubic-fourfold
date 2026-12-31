module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import Mathlib.Algebra.Order.Antidiag.Prod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_convolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_finite_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class

public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Genus-zero topological recursion after summing over integral degrees with fixed
numerical class. The two factors now run over the numerical antidiagonal. -/
theorem genusZeroTRR_numerical
    (Y : SmoothProjectiveComplexVariety)
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses Y.structureMap)]
    (ν : effectiveNumericalCurveClasses Y.structureMap)
    (s : ℕ) (k l m : ℕ) (p : Fin s → ℕ)
    (da db dc : ℕ) (d : Fin s → ℕ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    let C := fun (n : ℕ) (pw : Fin n → ℕ) (β' : effectiveNumericalCurveClasses Y.structureMap) (x : Fin n → ⨁ r : ℕ, H r) =>
      (descendantCorrelators Y n pw).2 β' x
    ∀ (a : H da) (b : H db) (c : H dc) (γ : (i : Fin s) → H (d i))
      {ι : Type} [Fintype ι] [DecidableEq ι] (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual : ι → ⨁ r : ℕ, H r),
      (∀ e, ∃ r, ∃ x : H r, T e = DirectSum.of H r x) →
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      let γH : Fin s → ⨁ r : ℕ, H r := fun i => DirectSum.of H (d i) (γ i)
      C (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) ν
            (Fin.cons (DirectSum.of H da a) (Fin.cons (DirectSum.of H db b)
              (Fin.cons (DirectSum.of H dc c) γH))) =
        ∑ dg ∈ Finset.antidiagonal ν,
        ∑ I : Finset (Fin s),
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          let sign : ℚ := (-1 : ℚ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ J.filter (· < i), d j))
          ∑ e : ι, sign *
            C (I.card + 2)
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0) dg.1
              (Fin.snoc (α := fun _ => ⨁ r : ℕ, H r)
                (Fin.cons (DirectSum.of H da a) (fun t => γH (eI t))) (T e)) *
            C (J.card + 3)
              (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))) dg.2
              (Fin.cons (Tdual e) (Fin.cons (DirectSum.of H db b)
                (Fin.cons (DirectSum.of H dc c) (fun t => γH (eJ t))))) := by
  classical
  intro TY H N eQ integral C a b c γ ι _F _D T Tdual hT hdual γH
  let P := projectiveEffectiveCurveHomology Y.over
  let q : P →+ ↥(effectiveNumericalCurveClasses Y.structureMap) :=
    (integralToNumericalCurveClass Y.over).codRestrict _
      (integralToNumericalCurveClass_mem_effective Y.over)
  let F := fun d => (integralToNumericalCurveClass_finite_fiber Y d).toFinset
  have hF : ∀ d x, x ∈ F d ↔ q x = d := by
    intro d x
    unfold F
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let f := fun (x y : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) =>
        ∑ I : Finset (Fin s),
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          let sign : ℚ := (-1 : ℚ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ J.filter (· < i), d j))
          ∑ e : ι, sign *
            (descendantCorrelators Y (I.card + 2)
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0)).1 x
              (Fin.snoc (α := fun _ => ⨁ r : ℕ, H r)
                (Fin.cons (DirectSum.of H da a) (fun t => γH (eI t))) (T e)) *
            (descendantCorrelators Y (J.card + 3)
              (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t)))))).1 y
              (Fin.cons (Tdual e) (Fin.cons (DirectSum.of H db b)
                (Fin.cons (DirectSum.of H dc c) (fun t => γH (eJ t)))))
  have hf : ∀ x y, f x y ≠ 0 → x ∈ P ∧ y ∈ P := by
    intro x y h
    obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp he
    obtain ⟨F₁⟩ := exists_stableMap_of_correlator_ne_zero Y _ _ x _ (mul_ne_zero_iff.mp h₁).2
    obtain ⟨F₂⟩ := exists_stableMap_of_correlator_ne_zero Y _ _ y _ h₂
    exact ⟨stableMap_mem_projectiveEffectiveCurveHomology Y F₁,
      stableMap_mem_projectiveEffectiveCurveHomology Y F₂⟩
  unfold C
  rw [descendantNumericalCorrelator_eq_sum_fiber]
  refine Eq.trans ?_ ((sum_fiber_finsum_convolution P q F hF ν f hf).trans ?_)
  · refine Finset.sum_congr rfl fun β _ => ?_
    exact (genusZeroTRR Y β.1 s k l m p da db dc d a b c γ T Tdual hT hdual).2
  · refine Finset.sum_congr rfl fun dg _ => ?_
    unfold f
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [descendantNumericalCorrelator_eq_sum_fiber,
      descendantNumericalCorrelator_eq_sum_fiber]
    conv_rhs =>
      lhs
      rw [Finset.mul_sum]
    rw [Finset.sum_mul_sum]

end HodgeAtoms
