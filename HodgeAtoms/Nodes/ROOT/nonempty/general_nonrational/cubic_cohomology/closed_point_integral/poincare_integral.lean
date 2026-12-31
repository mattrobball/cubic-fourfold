module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.projective_cohomological_class_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular MonoidalCategory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The rational integral of the Poincare dual of a rational homology class equals the
degree (augmentation) of that class. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.poincare_integral"]
theorem cohomologicalIntegral_eq_homologyAugmentation (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension N Y.hom] [ConnectedSpace Y.left]
    (a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Y.left 0)) :
    rationalIntegration N Y
      (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ
          (TopCat.of (ComplexPoint Y)) k) (2 * N)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) (2 * N)).inv
          (projectiveCohomologicalClass Y N 0 a))) =
    ((TopCat.of (ComplexPoint Y)).singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom
      (projectiveCycleClass Y 0 a) := by
  let T := TopCat.of (ComplexPoint Y)
  let cZ : Homology ℤ T (2 * N) :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
  let cQ : Homology ℚ T (2 * N) :=
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * N) cZ
  let γ := projectiveCohomologicalClass Y N 0 a
  let α := (cochainModelComparison ℚ T (2 * N)).inv γ
  have hcap :
      ((T.singularCap ℚ (ρ_ (ModuleCat.of ℚ ℚ)).inv (ρ_ (ModuleCat.of ℚ ℚ)).hom
        (2 * N) 0 (2 * N) (Nat.add_zero _) γ).hom cQ) = projectiveCycleClass Y 0 a := by
    simpa [T, cZ, cQ] using projectiveCohomologicalClass_cap N Y a
  have hfund : rationalFundamentalClass N Y = cQ := rfl
  have hintegration :
      rationalIntegration N Y (DirectSum.of (β := fun k => Cohomology ℚ T k) (2 * N) α) =
        cohomologyEquivDualHomology ℚ T (2 * N) α cQ := by
    rw [← hfund]
    exact rationalIntegration_degreeComponent N Y α
  have hcomparison :
      cohomologyEquivDualHomology ℚ T (2 * N) α cQ =
        (T.singularKronecker ℚ (2 * N) γ).hom cQ := by
    simpa [α] using rationalHodgeTauCetiKroneckerComparison T (2 * N) α cQ
  have hcapAugmentation :
      (T.singularKronecker ℚ (2 * N) γ).hom cQ =
        (T.singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom (projectiveCycleClass Y 0 a) := by
    have h := congrArg
      (fun f : Homology ℚ T (2 * N) ⟶ ModuleCat.of ℚ ℚ => f.hom cQ)
      (T.singularCap_comp_singularHomology₀ε ℚ (2 * N) (Nat.add_zero _) γ)
    change (T.singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom
        ((T.singularCap ℚ (ρ_ (ModuleCat.of ℚ ℚ)).inv (ρ_ (ModuleCat.of ℚ ℚ)).hom
          (2 * N) 0 (2 * N) (Nat.add_zero _) γ).hom cQ) =
      (T.singularKronecker ℚ (2 * N) γ).hom cQ at h
    exact h.symm.trans (congrArg (fun z =>
      (T.singularHomology₀ε (ModuleCat.of ℚ ℚ)).hom z) hcap)
  exact hintegration.trans (hcomparison.trans hcapAugmentation)

end HodgeAtoms
