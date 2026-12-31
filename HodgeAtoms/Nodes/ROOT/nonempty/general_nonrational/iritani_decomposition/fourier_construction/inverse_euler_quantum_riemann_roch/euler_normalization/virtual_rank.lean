module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses degreeOnNumericalQuotient)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

/-- On a homology class represented by a genus-zero stable map of numerical class `d`, the
virtual rank of the index of `E` is `rank(E) + c₁(E) · d`. -/
theorem stableMapIndexVirtualRank_eq_bundleRank_add_bundleFirstChernDegree
    (F : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (E : FiniteLocallyFreeSheaf F.scheme)
    (d : effectiveNumericalCurveClasses F.over.hom)
    (hβ : β ∈ representedStableMapHomologyClasses F.over d) :
    stableMapIndexVirtualRank F m β E =
      (bundleRank F E : ℤ) + bundleFirstChernDegree F E d := by
  let hd := Smooth.exists_smoothOfRelativeDimension F.structureMap
  let : SmoothOfRelativeDimension hd.choose F.over.hom := hd.choose_spec
  let : SecondCountableTopology (ComplexPoint F.over) :=
    @ComplexPoint.secondCountableTopology F.over _ _
      (SmoothOfRelativeDimension.smooth hd.choose F.over.hom)
  let : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  obtain ⟨n, f, hf⟩ := hβ
  rw [stableMapIndexVirtualRank_def, bundleFirstChernDegree_apply, bundleRank_def]
  dsimp only []
  set V' : FiniteLocallyFreeSheaf.FixedRank F.over.left (exists_isConstantRank F E).choose :=
    ⟨E, (exists_isConstantRank F E).choose_spec⟩ with hV'
  set hd' := Smooth.exists_smoothOfRelativeDimension F.structureMap with hhd'
  let : SmoothOfRelativeDimension hd'.choose F.over.hom := hd.choose_spec
  have hchern :
      algebraicVectorBundleFirstChernClass F.over hd'.choose (exists_isConstantRank F E).choose V' =
        algebraicLineBundleFirstChernClass F.over hd'.choose (FiniteLocallyFreeSheaf.det E) := by
    rw [algebraicVectorBundleFirstChernClass_eq_determinant]
    exact algebraicLineBundleFirstChernClass_eq_of_iso F.over hd'.choose
      (FiniteLocallyFreeSheaf.detIsoDeterminant V').symm
  have hpair := stableMapPointImageCycle_pairing F.over hd'.choose (FiniteLocallyFreeSheaf.det E) f
  have hsing :
      ((TopCat.of (ComplexPoint F.over)).singularKronecker ℤ 2
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint F.over)) 2).hom
          (algebraicVectorBundleFirstChernClass F.over hd'.choose
            (exists_isConstantRank F E).choose V'))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint F.over)) 2 β) =
      oneCyclePairing F.over.hom (FiniteLocallyFreeSheaf.det E)
        (markedMapPointImageCycle F.over.hom f.toStableMap.obj) := by
    rw [hchern, ← HodgeAtoms.IntegralKronecker.pairing_eq_singularKronecker]
    exact hpair.symm
  have hdeg :
      oneCyclePairing F.over.hom (FiniteLocallyFreeSheaf.det E)
          (markedMapPointImageCycle F.over.hom f.toStableMap.obj) =
        degreeOnNumericalQuotient F.over.hom (FiniteLocallyFreeSheaf.det E) d.1 := by
    have h1 :
        oneCyclePairing F.over.hom (FiniteLocallyFreeSheaf.det E)
            (markedMapPointImageCycle F.over.hom f.toStableMap.obj) =
          degreeOnNumericalQuotient F.over.hom (FiniteLocallyFreeSheaf.det E)
            (QuotientAddGroup.mk (markedMapPointImageCycle F.over.hom f.toStableMap.obj)) := rfl
    rw [h1, hf]
  rw [hsing, hdeg]

end HodgeAtoms.QRR
