module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.sheaf_naturality
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.integral_rational_model_comparison
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import TauCeti.Geometry.Manifold.Complex.Orientation
import Mathlib.Algebra.Category.ModuleCat.Algebra

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- On a smooth projective integral complex threefold `Y`, a positive integer multiple of every
rational `(1, 1)` Hodge class in `H²(Y(ℂ), ℚ)` (viewed in Tau Ceti's singular cohomology via
`cochainModelComparison`) equals the rational image of the integral first Chern class of an
invertible sheaf on `Y`. -/
theorem hodge_two_divisor_lift
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsLocallyNoetherian Y.left] [IsProjective Y.hom] [Smooth Y.hom]
    [SmoothOfRelativeDimension 3 Y.hom] [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (y : Cohomology ℚ (TopCat.of (ComplexPoint Y)) 2)
    (hy : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
        (fun k => (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)) 2 y) ∈
      (canonicalRationalHodgeStructure Y).piece (1, 1)) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (L : InvertibleSheaf Y.left),
      (m : ℚ) • ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y)) 2).hom.hom y) =
        (integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
          ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
            (algebraicLineBundleFirstChernClass Y 3 L)) := by
  let T := TopCat.of (ComplexPoint Y)
  have : CompactSpace (ComplexPoint Y) := inferInstance
  have : ∀ U : TopologicalSpace.Opens (ComplexPoint Y), ParacompactSpace U :=
    fun U => TopologicalSpace.opens_paracompactSpace_of_compact_chartedSpace
      (H := Fin 3 → ℂ) U
  have hY : «def.projective_variety» Y.left Y.hom := ⟨inferInstance, inferInstance⟩
  let h := (rationalCohomologyLinearEquivSingularCohomology Y 2).symm y
  have h11 : h ∈ hodgeClasses ℚ Y 1 := by
    change _ ∈ (canonicalRationalHodgeStructure Y).piece ((1 : ℕ), (1 : ℕ)) at hy
    rw [canonicalRationalHodgeStructure_piece_nat] at hy
    simp only [Submodule.mem_comap] at hy
    rw [TwistInvariance.totalBettiToDeRham_tmul_lof, one_smul] at hy
    obtain ⟨w, hw, hwx⟩ := hy
    have hwx' := DirectSum.of_injective 2 hwx
    rw [hwx'] at hw
    have hmem : ∀ {z : H^2(Y; ℚ)},
        fieldToDeRhamCohomologyLinear ℚ Y 2 z ∈ hodgePiece Y 1 1 2 →
        z ∈ hodgeClasses ℚ Y 1 := fun hz => hz
    exact hmem (by convert hw)
  obtain ⟨m, hm, D, hD⟩ := lefschetz11DivisorLift Y 3 hY h h11
  let L := D.toInvertibleSheaf
  let coefficientComparison := rationalSheafSingularCoefficientCompatibility Y 3 2
  let eQ := Classical.choose coefficientComparison
  let eCanon :=
    (rationalCohomologyLinearEquivSingularCohomology Y 2).trans
      (cochainModelComparison ℚ T 2).toLinearEquiv
  let dimensionExists := existsSmoothRelativeDimension Y
  let d := Classical.choose dimensionExists
  have : SmoothOfRelativeDimension d Y.hom :=
    Classical.choice (Classical.choose_spec dimensionExists)
  have heCanon : eCanon = eQ := by
    apply (Classical.choose_spec coefficientComparison).2 eCanon
    intro z
    change (cochainModelComparison ℚ T 2).hom
      (rationalCohomologyLinearEquivSingularCohomology Y 2 _) = _
    rw [integralRationalSheafComparisonNaturality Y d 2 z,
      HodgeAtoms.integralRationalModelComparison]
  refine ⟨m, hm, L, ?_⟩
  have hD' : eQ.symm ((integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass Y 3 L))) =
      (m : ℚ) • h := hD
  have hmul : eQ ((m : ℚ) • h) = (integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass Y 3 L)) := by
    rw [← eQ.apply_symm_apply ((integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass Y 3 L)))]
    exact congrArg eQ hD'.symm
  rw [← hmul, ← heCanon, map_smul]
  congr 1
  symm
  change (cochainModelComparison ℚ T 2).hom.hom
    ((rationalCohomologyLinearEquivSingularCohomology Y 2)
      ((rationalCohomologyLinearEquivSingularCohomology Y 2).symm y)) = _
  rw [(rationalCohomologyLinearEquivSingularCohomology Y 2).apply_symm_apply]

end HodgeAtoms
