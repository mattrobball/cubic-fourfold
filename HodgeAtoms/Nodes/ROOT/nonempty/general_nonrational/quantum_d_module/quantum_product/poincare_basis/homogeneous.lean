module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.Topology.Separation.Sigma

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- The complex cohomology basis attached to a homogeneous rational basis is homogeneous of the
same degrees. -/
theorem quantumPoincareBasis_homogeneous (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a) (j : Fin (L + 1)) :
    ∃ a, (quantumPoincareBasis Y φ).1 j =
      DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
        (deg j) a := by
  obtain ⟨a, ha⟩ := hφ j
  have hfst := quantumPoincareBasis_fst_apply Y φ j
  rw [ha] at hfst
  dsimp only at hfst
  refine ⟨DirectSum.component ℂ ℕ _ (deg j) ((quantumPoincareBasis Y φ).1 j), ?_⟩
  rw [DirectSum.ext_iff]
  intro n
  rw [hfst]
  by_cases hn : n = deg j
  · subst hn
    simp only [DirectSum.of_apply, dif_pos, DirectSum.component]
    rfl
  · have hW : (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
        ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.congrLinearEquiv fun k =>
            ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
                  (bettiHcCochainIso ℚ (TopCat.of Y.analyticPoint)).symm).toLinearEquiv ≪≫ₗ
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv)
          ((DirectSum.of _ (deg j)) a)) =
        DirectSum.of _ (deg j)
          ((complexCoefficients (ComplexPoint Y.over) (deg j)).1.1
            ((((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (deg j)).mapIso
                  (bettiHcCochainIso ℚ (TopCat.of Y.analyticPoint)).symm).toLinearEquiv ≪≫ₗ
              (actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg j)).symm.toLinearEquiv) a)) := by
      letI : ∀ n, Module ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of (ComplexPoint Y.over)))) :=
        fun n => Module.compHom _ (algebraMap ℚ ℂ)
      rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2, one_smul,
        HodgeAtoms.congrLinearEquiv_of, DirectSum.lmap_of]
    have hcomp : (complexPointULiftToBetti Y.over
        ((smoothProjectiveTotalBettiCoefficientComparison Y.over).1
          ((1 : ℂ) ⊗ₜ[ℚ] (DirectSum.congrLinearEquiv fun k =>
              ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
                    (bettiHcCochainIso ℚ (TopCat.of Y.analyticPoint)).symm).toLinearEquiv ≪≫ₗ
                (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv)
            ((DirectSum.of _ (deg j)) a)))) n = 0 := by
      rw [hW, complexPointULiftToBetti_of]
      simp [DirectSum.of_apply, dif_neg (Ne.symm hn)]
    simp only [DirectSum.of_apply, dif_neg (Ne.symm hn)]
    exact hcomp

/-- The degree of the unit in a homogeneous basis of the cohomology is zero. -/
theorem homogeneousBasis_unit_degree
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) : deg 0 = 0 := by
  by_contra h
  obtain ⟨a, ha⟩ := hφ 0
  apply φ.ne_zero 0
  have h1 : (DirectSum.of (fun n : ℕ => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)
      (deg 0) a) 0 = 0 := DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
  rw [← ha, hunit, DirectSum.of_eq_same] at h1
  rw [hunit, h1, map_zero]

end HodgeAtoms
