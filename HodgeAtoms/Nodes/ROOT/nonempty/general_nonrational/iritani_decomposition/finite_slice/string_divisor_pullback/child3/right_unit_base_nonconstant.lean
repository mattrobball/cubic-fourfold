module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.insertion_and_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_series_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkCoefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.quantum_product_point_first_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.perm_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.primary_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes in
/-- Nonconstant coefficients of the bulk correlator series with the unit in the
second fixed slot vanish. -/
@[blueprint "right_unit_base_nonconstant"]
theorem bulkCorrelatorSeries_rightUnit_nonconstant_coeff
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (i k : Fin (L + 1)) (w : ℤ)
    (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
    (curve : effectiveNumericalCurveClasses Y.over.hom)
    (h : K.1 ≠ 0 ∨ curve ≠ 0) :
    numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
        (bulkCorrelatorSeries Y A hA L φ deg hφ hunit i 0 k) w K curve = 0 := by
  obtain ⟨h1, h2, h3⟩ :=
    structureConstantSpecializationLeaf1_insertion_and_unit Y L φ deg hφ hunit
  have hhom : ∀ t, ∃ c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      bulkCorrelatorInsertion Y φ t = DirectSum.of _ (deg t) c := by
    intro t
    obtain ⟨c, hc⟩ := h2 t
    exact ⟨c, (h1 t).trans hc⟩
  choose c hc using hhom
  have hins : bulkCorrelatorInsertion Y φ 0 =
      DirectSum.of _ 0
        (TopCat.singularCohomologyZeroOne (k := ℂ)
          (TopCat.of (ComplexPoint Y.over))) := (h1 0).trans h3
  have hone : bulkCorrelatorInsertion Y φ 0 = 1 := by
    rw [hins]
    exact ((singularCohomologyCupAlgebra (TopCat.of (ComplexPoint Y.over)) ℂ).2.1.trans
      (congrArg (DirectSum.of _ 0) (TopCat.singularCohomologyZeroOne_def _).symm)).symm
  rw [bulkCorrelatorSeries_coefficient Y A hA L φ deg hφ hunit i 0 k w K curve]
  split_ifs with hw
  · apply bulkCoefficient_eq_zero_of_forall
    intro ℓ
    revert ℓ
    generalize hm_eq : (∑ j, (K.1 : Fin (L + 1) → ℕ) j) = m
    intro ℓ
    let r : Fin (3 + m) → ℕ := fun t => deg (Fin.append ![i, 0, k] ℓ t)
    let γc : ∀ t, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r t)) :=
      fun t => c (Fin.append ![i, 0, k] ℓ t)
    have hOrig : (fun t => DirectSum.of _ (r t) (γc t)) =
        (fun t => bulkCorrelatorInsertion Y φ (Fin.append ![i, 0, k] ℓ t)) :=
      funext fun t => (hc _).symm
    let σ : Equiv.Perm (Fin (3 + m)) :=
      Equiv.swap (Fin.castAdd m 0) (Fin.castAdd m 1)
    have hσdef : σ = Equiv.swap (Fin.castAdd m 0) (Fin.castAdd m 1) := rfl
    have hidx : ∀ t, t ≠ Fin.castAdd m 0 → t ≠ Fin.castAdd m 1 →
        Fin.append ![i, 0, k] ℓ t = Fin.append ![0, i, k] ℓ t := by
      intro t ht0 ht1
      induction t using Fin.addCases with
      | left s =>
        have hs0 : s ≠ 0 := fun hs => ht0 (by rw [hs])
        have hs1 : s ≠ 1 := fun hs => ht1 (by rw [hs])
        fin_cases s
        · exact absurd rfl hs0
        · exact absurd rfl hs1
        · simp [Fin.append_left]
      | right a => simp [Fin.append_right]
    have hSwapTu : (fun t => DirectSum.of _ (r (σ t)) (γc (σ t))) =
        (fun t => bulkCorrelatorInsertion Y φ (Fin.append ![0, i, k] ℓ t)) := by
      funext t
      by_cases ht0 : t = Fin.castAdd m 0
      · subst ht0
        rw [hσdef, Equiv.swap_apply_left]
        change DirectSum.of _ (deg (Fin.append ![i, 0, k] ℓ (Fin.castAdd m 1)))
            (c (Fin.append ![i, 0, k] ℓ (Fin.castAdd m 1))) =
          bulkCorrelatorInsertion Y φ (Fin.append ![0, i, k] ℓ (Fin.castAdd m 0))
        rw [Fin.append_left, Fin.append_left]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (hc 0).symm
      · by_cases ht1 : t = Fin.castAdd m 1
        · subst ht1
          rw [hσdef, Equiv.swap_apply_right]
          change DirectSum.of _ (deg (Fin.append ![i, 0, k] ℓ (Fin.castAdd m 0)))
              (c (Fin.append ![i, 0, k] ℓ (Fin.castAdd m 0))) =
            bulkCorrelatorInsertion Y φ (Fin.append ![0, i, k] ℓ (Fin.castAdd m 1))
          rw [Fin.append_left, Fin.append_left]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          exact (hc i).symm
        · have hσt : σ t = t := hσdef ▸ Equiv.swap_apply_of_ne_of_ne ht0 ht1
          rw [hσt]
          change DirectSum.of _ (deg (Fin.append ![i, 0, k] ℓ t))
              (c (Fin.append ![i, 0, k] ℓ t)) =
            bulkCorrelatorInsertion Y φ (Fin.append ![0, i, k] ℓ t)
          rw [hidx t ht0 ht1]
          exact (hc _).symm
    have hSwapZero : numericalPrimaryCorrelator Y (3 + m) curve
        (fun t => bulkCorrelatorInsertion Y φ (Fin.append ![0, i, k] ℓ t)) = 0 := by
      rw [numericalPrimaryCorrelator_eq_sum Y _ curve
        (representedStableMapHomologyClasses_finite Y curve).toFinset
        (fun β => Set.Finite.mem_toFinset _)]
      apply Finset.sum_eq_zero
      intro β hβ
      by_cases hm0 : m = 0
      · have hcurve : curve ≠ 0 := by
          rcases h with hK | hcurve
          · exfalso
            apply hK
            have hsum0 : ∑ j, (K.1 : Fin (L + 1) → ℕ) j = 0 := by rw [hm_eq, hm0]
            have hKj : ∀ j, K.1 j = 0 := by
              intro j
              have hle := Finset.single_le_sum (f := fun j => (K.1 : Fin (L + 1) → ℕ) j)
                (fun t _ => Nat.zero_le _) (Finset.mem_univ j)
              omega
            exact Finsupp.ext fun j => by simp [hKj j]
          · exact hcurve
        have hβne : β ≠ 0 := by
          intro hβ0
          obtain ⟨mm, F, hF⟩ := (Set.Finite.mem_toFinset _).mp hβ
          subst hβ0
          have h0mem : (0 : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) ∈
              representedStableMapHomologyClasses Y.over
                (0 : effectiveNumericalCurveClasses Y.structureMap) := by
            have hmem : (0 : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) ∈
                (representedStableMapHomologyClasses_finite Y
                  (0 : effectiveNumericalCurveClasses Y.structureMap)).toFinset := by
              rw [fiber_zero Y]
              simp
            exact (Set.Finite.mem_toFinset _).mp hmem
          obtain ⟨m0, F0, hF0⟩ := h0mem
          have hnum := stableMap_point_numericalClass_eq_of_same_homology Y mm m0 0 F F0
          exact hcurve (Subtype.ext (hF.symm.trans (hnum.trans hF0)))
        subst hm0
        have hfirst := primaryCorrelator_first_unit Y 2 β (Or.inl hβne)
          (fun t => bulkCorrelatorInsertion Y φ (Fin.append ![0, i, k] ℓ t.succ))
        convert hfirst using 2
        funext t
        induction t using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero]
          have hz : (0 : Fin (3 + 0)) = Fin.castAdd 0 0 := Fin.ext rfl
          rw [hz, Fin.append_left]
          exact hone
        | succ s => simp [Fin.cases_succ]
      · exact primaryCorrelator_eq_zero_of_unit Y (3 + m) (by omega) β _
          (Fin.castAdd m 0) (by rw [Fin.append_left]; exact hins)
    have hperm := numericalPrimaryCorrelator_perm_homogeneous Y (3 + m) curve σ r γc
    rw [hSwapTu, hOrig, hSwapZero] at hperm
    have hsign : (bulkKoszulSign (fun i => (r i : ℤ)) σ : ℂ) ≠ 0 := by
      rw [bulkKoszulSign.eq_def]
      exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
    exact (mul_eq_zero.mp hperm.symm).resolve_left hsign
  · rfl

end HodgeAtoms
