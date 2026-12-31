module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.chow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.pairing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.three
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.SpecialLinearGroup

public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- The genus-zero descendant string equation. For a smooth connected projective complex
variety `Y`, a curve class `β ∈ H₂(Y(ℂ), ℤ)` and `n` markings with `(n, β)` stable
(`β ≠ 0` or `n ≥ 3`), inserting the unit class `1 ∈ H^*(Y(ℂ), ℚ)` with no cotangent power in
front of the descendant insertions `ψ^{b_i} α_i` gives the sum, over the markings `i` with
`b_i ≥ 1`, of the correlators with `b_i` lowered by one. Separately, outside the stability
hypothesis, the three-point degree-zero descendant correlator at `β = 0` with all cotangent
powers zero and insertions `(1, a, b')` equals the Poincaré pairing `∫_Y a ∪ b'`. -/
@[blueprint "gw_descendant_string"]
theorem descendantString
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hstable : β ≠ 0 ∨ 3 ≤ n) (b : Fin n → ℕ)
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    ((descendantCorrelators Y (n + 1) (Fin.cons 0 b)).1 β (Fin.cons 1 α) =
      ∑ i : Fin n, if b i = 0 then 0 else
        (descendantCorrelators Y n (Function.update b i (b i - 1))).1 β α) ∧
    ∀ (a b' : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)),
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
      (descendantCorrelators Y 3 (fun _ => 0)).1 0 (Fin.cons 1 (Fin.cons a (Fin.cons b' Fin.elim0))) =
        integral (a * b') := by
  constructor
  · classical
    let M := Stack.stableMapDMRealization Y n β
    let M' := Stack.stableMapDMRealization Y (n + 1) β
    let q := (Stack.actualStabilizationStableRange Y n β hstable).2.val.2.1
    obtain ⟨hM, hM', flat, pure, proper, _, _, _⟩ :=
      Stack.unitForgetting Y n β hstable
    by_cases hneg : descendantCycleDim Y (n + 1) (Fin.cons 0 b) β < 0
    · have hL := descendantCorrelators_one_apply_neg Y (n + 1) (Fin.cons 0 b) β
        (Fin.cons 1 α) hneg
      rw [hL]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases hbi : b i = 0
      · simp [hbi]
      · simp only [hbi, if_false]
        have hdim := descendantCycleDim_update_eq_cons Y n β b i hbi
        exact descendantCorrelators_one_apply_neg Y n
          (Function.update b i (b i - 1)) β α (by rw [hdim]; exact hneg)
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤
        descendantCycleDim Y (n + 1) (Fin.cons 0 b) β by omega)
      have hd' : descendantCycleDim Y (n + 1) (Fin.cons 0 b) β = Int.ofNat d := by
        simpa only [← Int.ofNat_eq_natCast] using hd
      have hpair := descendantCorrelator_eq_pairing Y (n + 1) (Fin.cons 0 b) β
        (Fin.cons 1 α) d hd'
      rw [hpair]
      have hproj := descendantPairing_projection Y n β hstable α d
        hM hM' flat pure proper
        (descendantPsiCapClass Y (n + 1) β (Fin.cons 0 b) (d : ℤ))
      rw [hproj]
      have hchow := descendantPsiCapClass_chow Y n β hstable b
        hM hM' flat pure proper (d : ℤ)
      rw [hchow]
      have hzero := (descendantPairing_sum_zero Y n β d α).1
      have hsum := (descendantPairing_sum_zero Y n β d α).2 Finset.univ
        (fun i : Fin n => if b i = 0 then 0 else
          descendantPsiCapClass Y n β (Function.update b i (b i - 1)) (d : ℤ))
      rw [hsum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hbi : b i = 0
      · simp [hbi, hzero]
      · simp only [hbi, if_false]
        have hlow : descendantCycleDim Y n (Function.update b i (b i - 1)) β =
            Int.ofNat d := by
          rw [descendantCycleDim_update_eq_cons Y n β b i hbi, hd']
        exact (descendantCorrelator_eq_pairing Y n
          (Function.update b i (b i - 1)) β α d hlow).symm
  · intro a b'
    exact descendantStringThree Y a b'

end HodgeAtoms
