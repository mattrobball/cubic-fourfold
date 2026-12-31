module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.homogeneous_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cut_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cycle_pairing.api
public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open scoped Classical

open TauCeti.AlgebraicGeometry.Chow (ChowGroup)

set_option backward.isDefEq.respectTransparency false in
/-- Numerical recursion in the matching degree, summed only over the finite
effective splittings with stable labelled factors. -/
theorem genusZeroTRR_effective_stable
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (k l m : ℕ) (p : Fin s → ℕ)
    (da db dc : ℕ) (d : Fin s → ℕ)
    (hβ : β ∈ projectiveEffectiveCurveHomology Y.over)
    (hdeg : ((da + db + dc + ∑ i, d i : ℕ) : ℤ) =
      2 * descendantCycleDim Y (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β)
    (D : Finset (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
    (hD : ∀ δ, δ ∈ D ↔ δ ∈ projectiveEffectiveCurveHomology Y.over ∧
      β - δ ∈ projectiveEffectiveCurveHomology Y.over) :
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
    let C := fun (n : ℕ) (pw : Fin n → ℕ) (β' : AlgebraicTopology.Singular.IntegralSingularHomology
        2 (ComplexPoint Y.over)) (x : Fin n → ⨁ r : ℕ, H r) =>
      (descendantCorrelators Y n pw).1 β' x
    ∀ (a : H da) (b : H db) (c : H dc) (γ : (i : Fin s) → H (d i))
      {ι : Type} [Fintype ι] [DecidableEq ι] (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual : ι → ⨁ r : ℕ, H r),
      (∀ e, ∃ r, ∃ x : H r, T e = DirectSum.of H r x) →
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      let γH : Fin s → ⨁ r : ℕ, H r := fun i => DirectSum.of H (d i) (γ i)
      let term := fun (β₁ : AlgebraicTopology.Singular.IntegralSingularHomology
          2 (ComplexPoint Y.over)) =>
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter (fun I => β₁ ≠ 0 ∨ 3 ≤ I.card + 2),
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          let sign : ℚ := (-1 : ℚ) ^ (∑ i ∈ I, d i * (db + dc + ∑ j ∈ J.filter (· < i), d j))
          ∑ e : ι, sign *
            C (I.card + 2)
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0) β₁
              (Fin.snoc (α := fun _ => ⨁ r : ℕ, H r)
                (Fin.cons (DirectSum.of H da a) (fun t => γH (eI t))) (T e)) *
            C (J.card + 3)
              (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))) (β - β₁)
              (Fin.cons (Tdual e) (Fin.cons (DirectSum.of H db b)
                (Fin.cons (DirectSum.of H dc c) (fun t => γH (eJ t)))))
      C (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β
          (Fin.cons (DirectSum.of H da a) (Fin.cons (DirectSum.of H db b)
            (Fin.cons (DirectSum.of H dc c) γH))) =
        ∑ β₁ ∈ D, term β₁ := by
  intro TY H N eQ integral C a b c γ ι hι dι T Tdual hT hdual γH term
  let : ∀ n, AlgebraicGeometry.IsIntegral (schemePower Y.over n).left :=
    fun n => (schemePower_projective_integral Y n).1
  let : ∀ n, IsLocallyNoetherian (schemePower Y.over n).left :=
    fun n => (schemePower_projective_integral Y n).2.1
  let : ∀ n, IsProjective (schemePower Y.over n).hom :=
    fun n => (schemePower_projective_integral Y n).2.2.1
  let : ∀ n, LocallyOfFiniteType ((schemePower Y.over n).left ↘ Spec (.of ℂ)) :=
    fun n => (schemePower_projective_integral Y n).2.2.2.1
  let n := s + 3
  let A := fun k : ℤ => TensorProduct ℤ ℚ (ChowGroup (schemePower Y.over n).left k)
  let α : Fin (s + 3) → ⨁ r : ℕ, H r :=
    Fin.cons (DirectSum.of H da a) (Fin.cons (DirectSum.of H db b) (Fin.cons (DirectSum.of H dc c) γH))
  let pair := totalMixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n)))
    (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) α)
  let f := DirectSum.toModule ℚ ℤ (M := A) ℚ (fun k =>
    pair.comp (projectiveCycleClassTotal (schemePower Y.over n) k))
  have hn : 0 ≤ descendantCycleDim Y (s + 3) (Fin.cons (k + 1) (Fin.cons l (Fin.cons m p))) β := by
    omega
  have h := congrArg (fun z => f z) (trrEvaluationClass_gluing Y β s k l m p hβ hn D hD)
  dsimp only at h
  simp only [f, map_sum] at h
  erw [DirectSum.toModule_lof] at h
  dsimp only [C, term]
  rw [trrCyclePairing_descendant]
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro β₁ _
  apply Finset.sum_congr rfl
  intro I _
  erw [DirectSum.toModule_lof]
  let J := Iᶜ
  let eI := I.orderEmbOfFin rfl
  let eJ := J.orderEmbOfFin rfl
  let x := descendantEvaluationCycle Y (I.card + 2) β₁
    (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0)
  let y := descendantEvaluationCycle Y (J.card + 3) (β - β₁)
    (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t)))))
  refine (trrCutProduct_pairing Y s I _ _ da db dc d x y a b c γ T Tdual hT hdual).trans ?_
  apply Finset.sum_congr rfl
  intro e _
  rw [trrCyclePairing_descendant, trrCyclePairing_descendant]

end HodgeAtoms
