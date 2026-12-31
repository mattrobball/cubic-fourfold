module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.rational_cap_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.blowup.lefschetz_divisor_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.all_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Chow
open scoped DirectSum TensorProduct MonoidalCategory

namespace HodgeAtoms

/-- Capping an integral degree-2 cohomology class on a smooth projective complex threefold with its
rational fundamental class via `rationalCapTwo` equals the complex-oriented rational cap product of
its rational image in Tau Ceti's singular cohomology. -/
theorem rationalCapTwo_fundamentalClass_eq_complexPointRationalCap
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective Y.hom] [SmoothOfRelativeDimension 3 Y.hom]
    (c : Cohomology ℤ (TopCat.of (ComplexPoint Y)) 2) :
    rationalCapTwo (TopCat.of (ComplexPoint Y)) 2 c (rationalFundamentalClass 3 Y) =
      complexPointRationalCap Y 3 2 (by decide)
        ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom c)) := by
  let T := TopCat.of (ComplexPoint Y)
  let α : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (2 * 3 - 2 * 2)).obj (Opposite.op T) :=
    (integralCoefficientMap T 2).hom ((cochainModelComparison ℤ T 2).hom c)
  rw [rationalCapTwo_apply]
  change (T.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
      2 4 6 rfl α).hom (rationalFundamentalClass 3 Y) = complexPointRationalCap Y 3 2 (by decide) α
  rw [complexPointRationalCap_eq_standardCap Y 3 2 (by decide) rfl]
  simp only [cast_eq]
  rw [singularCapCohomologyModelComparison_bettiHcCochainIso ℚ T 2 4 α (rationalFundamentalClass 3 Y)]
  congr 1

/-- On a smooth projective complex threefold `Y`, the complex-oriented rational cap product of every
rational `(1, 1)` Hodge class in `H²(Y(ℂ), ℚ)` lies in the image of the homological projective
cycle class map `projectiveCycleClass Y 2`. -/
theorem hodge_two_cap_algebraic
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsLocallyNoetherian Y.left] [IsProjective Y.hom] [Smooth Y.hom]
    [SmoothOfRelativeDimension 3 Y.hom] [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (y : Cohomology ℚ (TopCat.of (ComplexPoint Y)) 2)
    (hy : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) 2 y) ∈
      (canonicalRationalHodgeStructure Y).piece (1, 1)) :
    complexPointRationalCap Y 3 2 (by decide)
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) 2).hom.hom y) ∈
      LinearMap.range (projectiveCycleClass Y (2 : ℤ)) := by
  classical
  let T := TopCat.of (ComplexPoint Y)
  obtain ⟨m, hm, L, hmyT⟩ := hodge_two_divisor_lift Y y hy
  let yT := (cochainModelComparison ℚ T 2).hom.hom y
  have hξ : genericPoint Y.left ∈ pointsOfDimension Y.left (3 : ℤ) :=
    genericPoint_mem_pointsOfDimension_of_smooth Y 3
  let a : ChowGroup Y.left (3 : ℤ) :=
    cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Y.left) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩
  have hcompat := (chernCapCompatible_iff Y 3 L 2 a).mp (chernCapCompatible_all Y 3 2 L a)
  change integralCycleClass Y 2 (chernCapNat Y L 2 a) =
    rationalCapTwo T 2 (algebraicLineBundleFirstChernClass Y 3 L)
      (integralCycleClass Y 3
        (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Y.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩)) at hcompat
  rw [integralCycleClass_genericPoint Y 3 hξ,
    rationalCapTwo_fundamentalClass_eq_complexPointRationalCap Y
      (algebraicLineBundleFirstChernClass Y 3 L),
    ← hmyT, integralCycleClass_apply] at hcompat
  have hsmul : complexPointRationalCap Y 3 2 (by decide) ((m : ℚ) • yT) =
      (m : ℚ) • complexPointRationalCap Y 3 2 (by decide) yT :=
    (complexPointRationalCap Y 3 2 (by decide)).map_smul (m : ℚ) yT
  rw [hsmul] at hcompat
  have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hMemMul : (m : ℚ) • complexPointRationalCap Y 3 2 (by decide) yT ∈
      LinearMap.range (projectiveCycleClass Y (2 : ℤ)) :=
    ⟨(1 : ℚ) ⊗ₜ[ℤ] chernCapNat Y L 2 a, hcompat⟩
  have hMemDiv := Submodule.smul_mem _ (m : ℚ)⁻¹ hMemMul
  rwa [inv_smul_smul₀ hmne] at hMemDiv

end HodgeAtoms
