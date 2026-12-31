module

public import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.linear_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option linter.style.haveILetI false in
/-- For every smooth projective complex variety there is a finite homogeneous complex basis of
its ordinary cohomology ring: every basis element lies in a single graded piece. There are
ordinary fundamental solution inputs for the same variety. -/
theorem exists_homogeneous_basis_inputs (Y : SmoothProjectiveComplexVariety) :
    ∃ (n : ℕ) (c : Module.Basis (Fin n) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
      (d : Fin n → ℕ),
      (∀ i, ∃ x, c i = DirectSum.of _ (d i) x) ∧
      ∃ (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
          List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
            Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        OrdinaryFundamentalSolutionInputs Y B cor := by
  obtain ⟨n, c, d, -, hc, -, -⟩ := exists_homogeneous_basis_with_unit Y
  refine ⟨n, c, d, hc, ?_⟩
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let Hq := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
  have hfin : FiniteDimensional ℚ (⨁ k : ℕ, AlgebraicTopology.Singular.Cohomology ℚ T k) :=
    TwistInvariance.finiteDimensional_totalBetti Y.over
  let eqQ : (⨁ k : ℕ, AlgebraicTopology.Singular.Cohomology ℚ T k) ≃ₗ[ℚ] Hq :=
    DirectSum.congrLinearEquiv fun k => (cochainModelComparison ℚ T k).toLinearEquiv
  haveI := hfin
  haveI : FiniteDimensional ℚ Hq := LinearEquiv.finiteDimensional eqQ
  obtain ⟨B, cor, hIn⟩ := exists_ordinaryFundamentalSolutionInputs Y (Module.finBasis ℚ Hq)
  exact ⟨B, cor, hIn⟩

end HodgeAtoms
