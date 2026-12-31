module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.projective_cohomological_class_cap_helpers.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.def.concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- The cohomological cycle class of a rational zero-cycle caps with the rational
fundamental class to its rational homological cycle class. -/
@[blueprint "projective_cohomological_class_cap"]
theorem projectiveCohomologicalClass_cap (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension N Y.hom] [ConnectedSpace Y.left]
    (a : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Y.left 0)) :
    let T := TopCat.of (ComplexPoint Y)
    let cZ : Homology ℤ T (2 * N) :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
    let cQ : Homology ℚ T (2 * N) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * N) cZ
    ((T.singularCap ℚ (ρ_ (ModuleCat.of ℚ ℚ)).inv (ρ_ (ModuleCat.of ℚ ℚ)).hom
        (2 * N) 0 (2 * N) (Nat.add_zero _) (projectiveCohomologicalClass Y N 0 a)).hom cQ) =
      projectiveCycleClass Y 0 a := by
  classical
  let T := TopCat.of (ComplexPoint Y)
  let cZ : Homology ℤ T (2 * N) :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
  let cQ : Homology ℚ T (2 * N) :=
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * N) cZ
  let ori := complexChartTauOrientation N (ComplexPoint Y)
  letI : ChartedSpace (Fin (2 * N) → ℝ) (ComplexPoint Y) := ori.choose
  let o := ori.choose_spec.choose
  show ((T.singularCap ℚ (ρ_ (ModuleCat.of ℚ ℚ)).inv (ρ_ (ModuleCat.of ℚ ℚ)).hom
        (2 * N) 0 (2 * N) (Nat.add_zero _) (projectiveCohomologicalClass Y N 0 a)).hom cQ) =
      projectiveCycleClass Y 0 a
  have hZ : cZ = (TauCeti.uliftIntHomologyIso T (2 * N)).hom
      (o.fundamentalClass (Module.finrank_fin_fun ℝ)) :=
    (integral_complex_fundamental_class N Y).unique
      (Classical.choose_spec (ExistsUnique.exists (integral_complex_fundamental_class N Y)))
      ori.choose_spec.choose_spec
  have hcQ : cQ = coefficientFundamentalClass ℚ (2 * N) (ComplexPoint Y) o := by
    rw [HodgeAtoms.coefficientFundamentalClass_value ℚ (2 * N) (ComplexPoint Y) o]
    exact congrArg (fun z => (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
      T (2 * N) z) hZ
  have hα : projectiveCohomologicalClass Y N 0 a =
      (smoothProjectivePoincareDuality Y N 0 (Nat.zero_le N)).toLinearMap
        (projectiveCycleClass Y 0 a) :=
    projectiveCohomologicalClass_ofNat_zero Y N a
  have hstep1 :
      ((T.singularCap ℚ (ρ_ (ModuleCat.of ℚ ℚ)).inv (ρ_ (ModuleCat.of ℚ ℚ)).hom
          (2 * N) 0 (2 * N) (Nat.add_zero _) (projectiveCohomologicalClass Y N 0 a)).hom cQ)
        = ((T.singularCap ℚ (λ_ (𝟙_ (ModuleCat ℚ))).inv (λ_ (𝟙_ (ModuleCat ℚ))).hom
          (2 * N) 0 (2 * N) (Nat.add_zero _) (projectiveCohomologicalClass Y N 0 a)).hom
            (coefficientFundamentalClass ℚ (2 * N) (ComplexPoint Y) o)) := by
    have hinv : (ρ_ (ModuleCat.of ℚ ℚ)).inv = (λ_ (𝟙_ (ModuleCat ℚ))).inv :=
      (CategoryTheory.MonoidalCategory.unitors_inv_equal (C := ModuleCat ℚ)).symm
    have hhom : (ρ_ (ModuleCat.of ℚ ℚ)).hom = (λ_ (𝟙_ (ModuleCat ℚ))).hom :=
      (CategoryTheory.MonoidalCategory.unitors_equal (C := ModuleCat ℚ)).symm
    rw [hcQ]
    rw [hinv]
    rw [hhom]
  have hstep2 :
      ((T.singularCap ℚ (λ_ (𝟙_ (ModuleCat ℚ))).inv (λ_ (𝟙_ (ModuleCat ℚ))).hom
          (2 * N) 0 (2 * N) (Nat.add_zero _) (projectiveCohomologicalClass Y N 0 a)).hom
            (coefficientFundamentalClass ℚ (2 * N) (ComplexPoint Y) o))
        = capFundamentalClass ℚ (2 * N) (ComplexPoint Y) o (2 * N) 0 (Nat.add_zero (2 * N))
            (cohomologyModelFun ℚ T (2 * N) (projectiveCohomologicalClass Y N 0 a)) :=
    tauCap_capFundamentalClass_modelFun ℚ (M := ComplexPoint Y) (2 * N) 0
      (Nat.add_zero (2 * N)) o (projectiveCohomologicalClass Y N 0 a)
  have hstep3 :
      capFundamentalClass ℚ (2 * N) (ComplexPoint Y) o (2 * N) 0 (Nat.add_zero (2 * N))
          (cohomologyModelFun ℚ T (2 * N) (projectiveCohomologicalClass Y N 0 a))
        = HodgeAtoms.Nodes.rationalCapWithFundamentalClass (2 * N) (ComplexPoint Y) o
            (2 * N) 0 (Nat.add_zero (2 * N)) (projectiveCohomologicalClass Y N 0 a) :=
    (HodgeAtoms.Nodes.rationalCapWithFundamentalClass_eq_capFundamentalClass (2 * N)
      (ComplexPoint Y) o (2 * N) 0 (Nat.add_zero (2 * N))
      (projectiveCohomologicalClass Y N 0 a)).symm
  have hstep4 :
      HodgeAtoms.Nodes.rationalCapWithFundamentalClass (2 * N) (ComplexPoint Y) o
          (2 * N) 0 (Nat.add_zero (2 * N)) (projectiveCohomologicalClass Y N 0 a)
        = complexPointRationalCap Y N 0 (Nat.zero_le N)
            (projectiveCohomologicalClass Y N 0 a) := by
    rw [HodgeAtoms.complexPointRationalCap_eq Y N 0 (Nat.zero_le N)]
    rfl
  have hstep5 :
      complexPointRationalCap Y N 0 (Nat.zero_le N) (projectiveCohomologicalClass Y N 0 a)
        = (smoothProjectivePoincareDuality Y N 0 (Nat.zero_le N)).symm
            (projectiveCohomologicalClass Y N 0 a) := by
    exact congrArg (fun f : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) (2 * N - 2 * 0)).obj (Opposite.op T) →ₗ[ℚ] Homology ℚ T (2 * 0) =>
          f (projectiveCohomologicalClass Y N 0 a))
      (HodgeAtoms.smoothProjectivePoincareDuality_eq_cap Y N 0 (Nat.zero_le N)).symm
  have hstep6 :
      (smoothProjectivePoincareDuality Y N 0 (Nat.zero_le N)).symm
          (projectiveCohomologicalClass Y N 0 a)
        = projectiveCycleClass Y 0 a := by
    rw [hα]
    exact (smoothProjectivePoincareDuality Y N 0 (Nat.zero_le N)).symm_apply_apply
      (projectiveCycleClass Y 0 a)
  exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans (hstep5.trans hstep6))))

end HodgeAtoms
