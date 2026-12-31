module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.level_zero_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.cone_restriction_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.curve_monomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

/-- The Novikov ring of the center carries its actual grading, which vanishes in odd degrees,
and the bulk coordinate degrees have the parity of the cohomology degrees. -/
theorem centerNovikovSeries_grading
    (Z : SmoothProjectiveComplexVariety)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over)))) :
    ∃ _ : GradedAlgebra (fun w : ℤ =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Z.over.hom AZ)
        (novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left)) w).comap
        (novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ).val.toLinearMap),
      (∀ w : ℤ, Odd w → (TauCeti.NovikovSeries.gradeBy ℂ
          (energyOnEffectiveNumericalClasses Z.over.hom AZ)
          (novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left)) w).comap
          (novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ).val.toLinearMap = ⊥) ∧
      (∀ i : Fin (L + 1), ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2)) := by
  obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Z AZ hAZ L φ e hφ hunit
  exact ⟨grading, even, parity⟩

/-- For any target completion satisfying the center substitution predicate, every degree component
of the image of the Novikov monomial of a curve class with nonzero image agrees at level `0` with
that of a cone tensor without constant term. -/
theorem centerLaurentSeriesSubstitutionSpec_level_zero
    (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme)
    (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ)
    (wt : C →+ ℝ) (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (π : effectiveNumericalCurveClasses Z.over.hom →+ C)
    (ν : effectiveNumericalCurveClasses Z.over.hom →+ ℤ)
    (T : AlgCat ℂ) (F : actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit →+* T)
    (h : centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd C degC wt degA
      laur tgt π ν T F)
    (c : effectiveNumericalCurveClasses Z.over.hom) (hc : π c ≠ 0) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ hT : tgt.algebra = T, ∀ w : ℤ, ∃ z, coneBulkConstantTerm ℂ laur.1 C d z = 0 ∧
      (tgt.quotData.quotientTower w).limπ 0 (degreewiseCompletionComponent tgt.quotData
          ((eqToIso (hT.symm.trans tgt.algebra_eq)).toAlgEquiv
            (F (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit c))) w) =
        (tgt.quotData.quotientTower w).limπ 0 (degreewiseCompletionComponent tgt.quotData
          (degreewiseCompletionCanonicalMap tgt.quotData z) w) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have series := centerNovikovSeries_grading Z AZ hAZ L φ e hφ hunit
  obtain ⟨hT, -, hfinite⟩ := h
  refine ⟨hT, fun w => ?_⟩
  obtain ⟨s, hs⟩ := hfinite (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit c) w 0
  have h1 := hs s (Finset.Subset.refl s)
  beta_reduce at h1
  refine ⟨_, ?_, (congrArg (fun y => (tgt.quotData.quotientTower w).limπ 0
    (degreewiseCompletionComponent tgt.quotData y w))
      (eqToIso_algEquiv_apply (hT.symm.trans tgt.algebra_eq) _)).trans h1⟩
  refine coneBulkConstantTerm_sum_smul_eq_zero s _ _ fun m _ hm0 => ?_
  by_cases hm : m.1.2 = c
  · exact coneBulkConstantTerm_units_smul_single_tmul _ _ _ (by rw [hm]; exact hc) _
  · refine absurd (dite_eq_right_iff.mpr fun hI => ?_) hm0
    exact actualZBulkCurveMonomial_coefficient Z AZ hAZ L φ e hφ hunit c series _ _ hI _ rfl
      m.1.2 hm

end HodgeAtoms
