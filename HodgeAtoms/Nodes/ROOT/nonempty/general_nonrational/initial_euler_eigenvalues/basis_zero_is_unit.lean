module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.unit_class_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.unit_input
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The zeroth vector of the complex Poincaré basis is the cup-product unit when the rational
basis starts with the cohomology unit. -/
@[blueprint "basis_zero_is_unit"]
theorem basisZero_isUnit
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    let T := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    letI : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
    let cupComparison := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ T n).symm.toLinearEquiv
    let e := ((quantumPoincareBasis Y φ).1).map cupComparison.symm
    e 0 = 1 := by
  intro T H cupComparison e
  have hcomp : ∀ (K : Type) [Field K],
      (cochainModelComparison K T 0).toLinearEquiv
        (Singular.cohomologyUnitZero K T) =
      TopCat.singularCohomologyZeroOne (k := K) T := by
    intro K _instK
    have h := cochainModelComparison_symm_singularCohomologyZeroOne K T
    have h2 := congrArg (cochainModelComparison K T 0).toLinearEquiv h
    simpa using h2.symm
  have hraw : ((HomologicalComplex.homologyFunctor (ModuleCat ℚ)
        (ComplexShape.up ℕ) 0).mapIso (bettiHcCochainIso ℚ T).symm).toLinearEquiv
      (Singular.cohomologyUnitZero ℚ T) =
      TopCat.singularCohomologyZeroOne (k := ℚ) T := by
    have h := hcomp ℚ
    rw [cochainModelComparison_eq_homologyMapIso] at h
    exact h
  have hlift : (DirectSum.congrLinearEquiv fun k : ℕ =>
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
          (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv)
      (φ 0) =
      DirectSum.of _ 0 ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
        (TopCat.singularCohomologyZeroOne (k := ℚ) T)) := by
    rw [hunit]
    refine Eq.trans (HodgeAtoms.congrLinearEquiv_of _ 0 _) ?_
    exact congrArg (DirectSum.of _ 0) (congrArg _ hraw)
  have hcoeffUnit : (complexCoefficients (ComplexPoint Y.over) 0).1.1
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
          (TopCat.singularCohomologyZeroOne (k := ℚ) T)) =
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ T).1).inv.hom
        (TopCat.singularCohomologyZeroOne (k := ℂ) T) := by
    have h := complexCoefficients_cupPower_zero Y.over
      (0 : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2)
    have hpow : (singularCohomologyCupPower (TopCat.of (ComplexPoint Y.over))
          (0 : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ
            (ModuleCat.of ℚ ℚ) 2)).1 0 =
        TopCat.singularCohomologyZeroOne (k := ℚ) (TopCat.of (ComplexPoint Y.over)) :=
      (singularCohomologyCupPower _ _).2.1.trans
        (TopCat.singularCohomologyZeroOne_def (k := ℚ) _).symm
    rw [hpow] at h
    exact h
  have hcoeff : (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
        ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of _ 0
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
            (TopCat.singularCohomologyZeroOne (k := ℚ) T))) =
      DirectSum.of _ 0 ((complexCoefficients (ComplexPoint Y.over) 0).1.1
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
          (TopCat.singularCohomologyZeroOne (k := ℚ) T))) := by
    rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2]
    simp [DirectSum.lmap_of]
  have hULift : complexPointULiftToBetti Y.over
        (DirectSum.of _ 0 (((HomologicalComplex.homologyFunctor (ModuleCat ℂ)
            (ComplexShape.up ℕ) 0).mapIso (singularCochainULiftIso ℂ T).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) T))) =
      DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
        (Singular.cohomologyUnitZero ℂ T) := by
    refine Eq.trans (HodgeAtoms.congrLinearEquiv_of _ 0 _) ?_
    exact congrArg (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0)
      (unitClass_comparison Y)
  have stepA : complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.congrLinearEquiv fun k : ℕ =>
            ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
              (bettiHcCochainIso ℚ T).symm).toLinearEquiv.trans
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv)
            (φ 0))) =
      complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of _ 0
            ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).symm.toLinearEquiv
              (TopCat.singularCohomologyZeroOne (k := ℚ) T)))) :=
    congrArg _ (congrArg _ (congrArg (fun x => (1 : ℂ) ⊗ₜ[ℚ] x) hlift))
  have hq0 : (quantumPoincareBasis Y φ).1 0 =
      DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
        (Singular.cohomologyUnitZero ℂ T) := by
    refine Eq.trans (quantumPoincareBasis_fst_apply Y φ 0) ?_
    refine Eq.trans stepA ?_
    refine Eq.trans (congrArg _ hcoeff) ?_
    refine Eq.trans ?_ hULift
    exact congrArg (fun y => complexPointULiftToBetti Y.over (DirectSum.of _ 0 y)) hcoeffUnit
  show (((quantumPoincareBasis Y φ).1).map cupComparison.symm) 0 = 1
  rw [Module.Basis.map_apply, hq0]
  have hcup : cupComparison.symm
        (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
          (Singular.cohomologyUnitZero ℂ T)) =
      DirectSum.of H 0 (TopCat.singularCohomologyZeroOne (k := ℂ) T) := by
    have h1 : ∀ (F : ∀ n : ℕ,
          (↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) ≃ₗ[ℂ]
            Singular.Cohomology ℂ T n),
        (DirectSum.congrLinearEquiv F).symm
          (DirectSum.of _ 0 (Singular.cohomologyUnitZero ℂ T)) =
          DirectSum.of H 0 ((F 0).symm (Singular.cohomologyUnitZero ℂ T)) := by
      intro F
      rw [LinearEquiv.symm_apply_eq, HodgeAtoms.congrLinearEquiv_of,
        LinearEquiv.apply_symm_apply]
    rw [h1]
    congr 1
    simpa using hcomp ℂ
  rw [hcup, ← singularCohomology_gOne_eq T ℂ]
  exact DirectSum.of_zero_one H

end HodgeAtoms

end
