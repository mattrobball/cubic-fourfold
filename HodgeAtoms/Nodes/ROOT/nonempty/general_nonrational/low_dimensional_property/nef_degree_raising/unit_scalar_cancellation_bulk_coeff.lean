module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.primary_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
import HodgeAtoms.Blueprint.Attr

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- With a nonzero bulk exponent, the restricted coefficient with a unit first
insertion vanishes. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_bulk_coeff"]
theorem unitScalarCancellation_bulk_coeff
    (S : SmoothProjectiveComplexVariety) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces S).1.1)
    (d : effectiveNumericalCurveClasses S.structureMap)
    (v w : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n)
    (ex : Option {i : Fin (s + 1) // m < i.val} →₀ ℕ) (hex : ex ≠ 0) :
    restrictedProductCoefficient S s m
      (fun j => complexBettiToTauCeti (TopCat.of (ComplexPoint S.over))
        (restrictedBulkInsertion S s φ j))
      d
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over))
        (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n)
          0 (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))))
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) v)
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) w) ex = 0 := by
  classical
  let T : TopCat := TopCat.of (ComplexPoint S.over)
  let H : ℕ → Type := fun n =>
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  let unit : ⨁ n : ℕ, H n := DirectSum.of H 0 (T.singularCohomologyZeroOne (k := ℂ))
  have hunit : complexBettiToTauCeti T
      (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0 (Singular.cohomologyUnitZero ℂ T)) =
      unit := by
    change DirectSum.lmap (fun r => (complexBettiCompare T r).symm.toLinearMap)
      (DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ T n) 0 _) = _
    rw [DirectSum.lmap_lof]
    apply congrArg (DirectSum.of H 0)
    apply (complexBettiCompare T 0).injective
    exact ((complexBettiCompare T 0).apply_symm_apply _).trans
      (cochainModelComparison_symm_singularCohomologyZeroOne ℂ T).symm
  rw [hunit]
  have vanishes (L : List (⨁ n : ℕ, H n)) (hne : L ≠ []) :
      numericalPrimaryCorrelator S (3 + L.length) d
        (Fin.append ![unit, complexBettiToTauCeti T v, complexBettiToTauCeti T w] L.get) = 0 := by
    cases L with
    | nil => exact (hne rfl).elim
    | cons a rest =>
      let x : Fin ((3 + rest.length) + 1) → ⨁ n : ℕ, H n :=
        Fin.append (m := 3) (n := (a :: rest).length)
          ![unit, complexBettiToTauCeti T v, complexBettiToTauCeti T w] (a :: rest).get
      have first : x = Fin.cases 1 (fun j => x j.succ) := by
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        change (Fin.append ![unit, complexBettiToTauCeti T v, complexBettiToTauCeti T w]
          (a :: rest).get) (Fin.castAdd _ (0 : Fin 3)) = 1
        rw [Fin.append_left]
        change DirectSum.of H 0 (T.singularCohomologyZeroOne (k := ℂ)) = _
        rw [DirectSum.one_def, TopCat.singularCohomologyZeroOne_def]
        rfl
      let hfin := representedStableMapHomologyClasses_finite S d
      change numericalPrimaryCorrelator S ((3 + rest.length) + 1) d x = 0
      rw [numericalPrimaryCorrelator_eq_sum S _ d hfin.toFinset
        (fun _ => Set.Finite.mem_toFinset hfin)]
      apply Finset.sum_eq_zero
      intro β _
      rw [first]
      exact primaryCorrelator_first_unit S (3 + rest.length) β (Or.inr (by omega)) _
  unfold restrictedProductCoefficient
  refine div_eq_zero_iff.2 (Or.inl (vanishes _ ?_))
  intro hnil
  obtain ⟨hzero, htail⟩ := List.append_eq_nil_iff.mp hnil
  apply hex
  ext i
  cases i with
  | none => simpa using congrArg List.length hzero
  | some j =>
    have hj : j ∈ (Finset.univ : Finset {i : Fin (s + 1) // m < i.val}).sort (· ≤ ·) := by simp
    have hempty := List.flatMap_eq_nil_iff.mp htail j hj
    simpa using congrArg List.length hempty

end HodgeAtoms
